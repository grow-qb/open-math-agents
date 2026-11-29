import BalancedPotential

namespace LTS142.DigitCeiling
open Finset
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]

def padded (D : Finset V) (f : ↑D → ℤ) (b : ℤ) (y : V) := if h : y∈D then f ⟨y,h⟩ else b

theorem sum_padded (D : Finset V) (f : ↑D → ℤ) (b : ℤ) :
    ∑ y, padded D f b y=(Dᶜ.card:ℤ)*b+∑ x, f x := by
  classical
  have split := sum_sdiff (f:=padded D f b) (subset_univ D)
  have low : ∑ x∈D, padded D f b x=∑ x, f x := by
    rw [←sum_coe_sort]
    apply sum_congr rfl; intro x _; simp [padded,x.property]
  rw [←split,low]
  congr 1
  calc
    _ = ∑ _x∈(univ\D), b := by apply sum_congr rfl; intro x hx; simp [padded,(mem_sdiff.mp hx).2]
    _ = _ := by simp [compl_eq_univ_sdiff]

/-- A probe fixes its anchor role and runs through every ambient symbol
once in each other role. For step d the vector of roles is probe d. -/
theorem probe_score [Nonempty I] [Nonempty V] (D Z : Finset V) (F : I → ↑D → ℤ)
    (hf : Centered F) {M : ℤ} (hM : 0<M) (low : ∀ i x, -M≤F i x)
    (j : I) (x : ↑D) (anchor : F j x= -M) (probe : V → I → V)
    (fixed : ∀ d, probe d j=x.val) (perm : ∀ i, i≠j → Function.Bijective (fun d => probe d i))
    (margin : (Fintype.card I:ℤ)*(Z.card:ℤ)+((Fintype.card I:ℤ)-1)^2*(Dᶜ.card:ℤ)<(Fintype.card V:ℤ)) :
    ∃ (d : V) (v : I → ↑D), d∉Z ∧ (∀ i, (v i).val=probe d i) ∧
      (Fintype.card V:ℤ)*score F v≤ -M := by
  classical
  let k : ℤ := Fintype.card I
  let p : ℤ := Fintype.card V
  let H : ℤ := Dᶜ.card
  let pad := (k-1)*M
  let G (i : I) := padded D (F i) pad
  have hk : 0<k := by dsimp [k]; exact_mod_cast Fintype.card_pos (α:=I)
  have hp : 0<p := by dsimp [p]; exact_mod_cast Fintype.card_pos (α:=V)
  have hpad : 0≤pad := mul_nonneg (by omega) hM.le
  have gsum (i : I) : ∑ y, G i y=H*pad := by rw [show G i=padded D (F i) pad by rfl,sum_padded,hf i,add_zero]
  have floorG (i : I) (y : V) : -M≤G i y := by
    unfold G padded; split
    · exact low _ _
    · omega
  let W (d : V) := (∑ i, G i (probe d i))+(if d∈Z then k*M else 0)
  have single (i : I) : (∑ d, G i (probe d i))=if i=j then p*(-M) else H*pad := by
    by_cases eq : i=j
    · subst i; simp [fixed,G,padded,x.property,anchor,p]
    · rw [if_neg eq,←gsum]
      exact (Equiv.ofBijective _ (perm _ eq)).sum_comp _
  have kminus (i : I) : (((univ.erase i).card:ℕ):ℤ)=k-1 := by
    simp [k,Nat.cast_sub (show 1≤Fintype.card I from Fintype.card_pos)]
  have totalRows : ∑ d, ∑ i, G i (probe d i)=p*(-M)+(k-1)*(H*pad) := by
    rw [sum_comm,←add_sum_erase univ _ (mem_univ j),single,if_pos rfl]
    congr 1
    calc
      _ = ∑ _i∈univ.erase j, H*pad := by
        apply sum_congr rfl; intro i hi; rw [single,if_neg (mem_erase.mp hi).1]
      _ = _ := by simp only [sum_const,nsmul_eq_mul,kminus]
  have holes : ∑ d:V, (if d∈Z then k*M else 0)=(Z.card:ℤ)*(k*M) := by
    simp [sum_ite]
  have negSum : ∑ d, W d≤ -M := by
    simp only [W,sum_add_distrib,totalRows,holes]
    change k*(Z.card:ℤ)+(k-1)^2*H<p at margin
    have hm := mul_le_mul_of_nonneg_right (show k*(Z.card:ℤ)+(k-1)^2*H+1≤p by omega) hM.le
    dsimp [pad]; nlinarith only [hm]
  obtain ⟨d,_,mind⟩ := exists_min_image univ W univ_nonempty
  have avg := sum_le_sum (s:=univ) (f:=fun _ : V => W d) (g:=W) mind
  simp only [sum_const,card_univ,nsmul_eq_mul] at avg
  have saving : p*W d≤ -M := avg.trans negSum
  have wd : W d<0 := by by_contra! hh; have := mul_nonneg hp.le hh; omega
  have miss : d∉Z := by
    intro hd
    have bound := sum_le_sum (s:=univ) (f:=fun _ : I => -M) (g:=fun i => G i (probe d i))
      (fun i _ => floorG _ _)
    simp only [sum_const,card_univ,nsmul_eq_mul] at bound
    change k*(-M)≤_ at bound
    dsimp only [W] at wd; rw [if_pos hd] at wd; nlinarith only [wd,bound]
  have allIn (i : I) : probe d i∈D := by
    by_contra no
    have eq : G i (probe d i)=pad := by simp [G,padded,no]
    have bound := sum_le_sum (s:=univ.erase i) (f:=fun _ : I => -M) (g:=fun u => G u (probe d u))
      (fun u _ => floorG _ _)
    simp only [sum_const,nsmul_eq_mul,kminus] at bound
    have dec := add_sum_erase univ (fun u => G u (probe d u)) (mem_univ i)
    rw [eq] at dec
    dsimp only [W] at wd; rw [if_neg miss,add_zero] at wd
    dsimp only [pad] at dec; nlinarith only [wd,bound,dec]
  let v (i : I) : ↑D := ⟨probe d i,allIn i⟩
  refine ⟨d,v,miss,fun _ => rfl,?_⟩
  have eq : W d=score F v := by simp [W,score,G,padded,allIn,miss,v]
  rwa [eq] at saving

end LTS142.DigitCeiling
