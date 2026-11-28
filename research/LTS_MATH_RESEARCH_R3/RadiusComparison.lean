import ExtremalShiftLayers
import LifetimeScale

namespace LTS142.Rulers
open Finset Filter

/-- Radius feasibility for a k-free restricted midpoint basis. Boundary
targets with insufficient room for the full radius are omitted. -/
def Feasible (k N B : ℕ) : Prop := 0<B ∧ ∃ A⊆Icc 1 N,
  (A:Set ℕ).IsAPOfLengthFree (k:ℕ) ∧ ∀ x : ℕ, B≤x → x+B≤N →
    ∃ d : ℕ, 0<d ∧ d<B ∧ x-d∈A ∧ x+d∈A

theorem feasible_exists (k N : ℕ) : ∃ B, Feasible k N B := by
  refine ⟨N+1,by omega,∅,empty_subset _,?_,?_⟩
  · intro S hS h
    have he : S=∅ := Set.subset_empty_iff.mp (by simpa only [coe_empty] using hS)
    obtain ⟨a,d,hh,_⟩ := h
    simp [he] at hh
    simp [← hh]
  · intro x hl hu; omega

noncomputable def localRadius (k N : ℕ) : ℕ := by
  classical
  exact Nat.find (feasible_exists k N)

theorem radius_spec (k N : ℕ) : Feasible k N (localRadius k N) := by
  classical
  exact Nat.find_spec (feasible_exists k N)

theorem least_radius {k N B : ℕ} (h : Feasible k N B) : localRadius k N≤B := by
  classical
  exact Nat.find_min' (feasible_exists k N) h

theorem four_adaptive {N : ℕ} (hN : 0<N) : localRadius 4 N≤adaptiveRadius N := by
  classical
  apply least_radius
  have hB : 0<adaptiveRadius N := by unfold adaptiveRadius; positivity
  obtain ⟨S,hfree,hcover⟩ := radius_from_coloring N hN
  let A := (Icc 1 N).filter fun x : ℕ => S (x:ℤ)
  refine ⟨hB,A,filter_subset _ _,?_,?_⟩
  · apply (Erdos142Ambient.official_free_iff _ 4 (by decide)).mpr
    intro x d hd hall
    have he : (d:ℤ)=0 := by
      apply hfree (x:ℤ) (d:ℤ)
      intro i
      have hh := (mem_filter.mp (show x+i.val*d∈A from hall i.val i.isLt)).2
      simpa using hh
    omega
  · intro x hl hu
    obtain ⟨d,hd,hr,ha,hb⟩ := hcover x (by positivity) (by exact_mod_cast (show x≤N by omega))
    refine ⟨d.toNat,by omega,by omega,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩⟩
    · have hh : ((x-d.toNat:ℕ):ℤ)=x-d := by omega
      simpa only [hh] using ha
    · have hh : ((x+d.toNat:ℕ):ℤ)=x+d := by omega
      simpa only [hh] using hb

theorem covered_size {N B : ℕ} (hB : 0<B) (A : Finset ℕ)
    (hc : ∀ x : ℕ, B≤x → x+B≤N → ∃ d : ℕ, 0<d ∧ d<B ∧ x-d∈A ∧ x+d∈A) :
    N/B-1≤A.card := by
  classical
  let m := N/B-1
  let t (i : Fin m) := (i.val+1)*B
  have pick (i : Fin m) : ∃ y∈A, i.val*B<y ∧ y≤t i := by
    have hlt := i.isLt
    have hq : i.val+2≤N/B := by dsimp [m] at hlt; omega
    have hn := (Nat.le_div_iff_mul_le hB).mp hq
    have ht : t i+B≤N := by dsimp [t]; nlinarith only [hn]
    obtain ⟨d,hd,hu,ha,_⟩ := hc (t i) (by dsimp [t]; rw [Nat.add_mul,one_mul]; omega) ht
    refine ⟨t i-d,ha,?_,Nat.sub_le ..⟩
    dsimp [t]; rw [Nat.add_mul,one_mul]; omega
  choose y hmem hlow hhigh using pick
  have inj : Function.Injective y := by
    intro i j he
    by_contra h
    have ne : i.val≠j.val := fun hn => h (Fin.ext hn)
    have cmp (k s : Fin m) (h : k.val<s.val) : y k<y s := by
      have hh := Nat.mul_le_mul_right B (show k.val+1≤s.val from h)
      exact (hhigh k).trans_lt (hh.trans_lt (hlow s))
    rcases lt_or_gt_of_ne ne with h|h
    · exact (cmp i j h).ne he
    · exact (cmp j i h).ne he.symm
  have sub : univ.image y⊆A := by
    intro v hv; obtain ⟨i,_,rfl⟩ := mem_image.mp hv; exact hmem i
  simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fin,m] using card_le_card sub

/-- The true relative extremal density bounds the new radius from below. -/
theorem four_radius_lower (N : ℕ) :
    N<(Set.IsAPOfLengthFree.maxCard 4 N+2)*localRadius 4 N := by
  let B := localRadius 4 N
  obtain ⟨hB,A,hA,hf,hc⟩ := radius_spec 4 N
  have hh := (covered_size hB A hc).trans (four_cap hA hf)
  apply (Nat.div_lt_iff_lt_mul hB).mp
  omega

/-- Conversely the radius is polynomial in the inverse actual extremal
density and one logarithmic covering factor. -/
theorem four_radius_upper {N : ℕ} (hN : 0<N) :
    localRadius 4 N*(Set.IsAPOfLengthFree.maxCard 4 N)^13≤
      (40*N*(Nat.log 2 (N+1)+1))^13 := by
  let r := Set.IsAPOfLengthFree.maxCard 4 N
  let C := shiftCount N
  obtain ⟨E,hE,hf,hr,he⟩ := signed_extremizer hN
  obtain ⟨A,hA,_,heq,_⟩ := Erdos142Ambient.official_extremizer hN (show 0<3 by decide)
  have hrc : r≤N := by
    have h := card_le_card hA
    change A.card=r at heq
    simpa [heq] using h
  have hpos : 0<r := by change 0<Set.IsAPOfLengthFree.maxCard 4 N; rwa [← he]
  have hC : 0<C := by dsimp [C,shiftCount]; positivity
  let m := Nat.log 2 (5*C)
  have hl : 2^m≤5*C := Nat.pow_log_le_self _ (by positivity)
  have hpow : 2^(m+1)≤10*C := by rw [pow_succ]; omega
  have hbound : adaptiveRadius N≤(10*C)^13 := calc
    _ ≤ ((2:ℕ)^13)^(m+1) := Nat.pow_le_pow_left (by decide) _
    _ = (2^(m+1))^13 := by rw [← pow_mul,← pow_mul]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_left hpow _
  have scale : ((2*N+1)/r+1)*r≤4*N := by
    have hh := Nat.div_mul_le_self (2*N+1) r
    rw [Nat.add_mul,one_mul]; omega
  have hscaled := Nat.mul_le_mul_left (10*(Nat.log 2 (N+1)+1)) scale
  have hfin : (10*C)*r≤40*N*(Nat.log 2 (N+1)+1) := by
    dsimp only [C,shiftCount,r] at *
    nlinarith only [hscaled]
  calc
    _ ≤ (10*C)^13*r^13 := Nat.mul_le_mul_right _ ((four_adaptive hN).trans hbound)
    _ = ((10*C)*r)^13 := (Nat.mul_pow ..).symm
    _ ≤ _ := Nat.pow_le_pow_left hfin _

/-- Three-free sets display a qualitatively different local radius:
any basis on every interior midpoint must have radius greater than N/4. -/
theorem three_radius_linear (N : ℕ) : N<4*localRadius 3 N := by
  let B := localRadius 3 N
  obtain ⟨hB,A,hA,hf,hc⟩ := radius_spec 3 N
  change N<4*B
  by_contra! hn
  have banned (x : ℕ) (hl : B≤x) (hu : x+B≤N) : x∉A := by
    intro hx
    obtain ⟨d,hd,hr,h₀,h₂⟩ := hc x hl hu
    apply (Erdos142Ambient.official_free_iff _ 3 (by decide)).mp hf (x-d) d hd
    intro i hi
    interval_cases i
    · simpa using h₀
    · change x-d+1*d∈A; rw [show x-d+1*d=x by omega]; exact hx
    · change x-d+2*d∈A; rw [show x-d+2*d=x+d by omega]; exact h₂
  obtain ⟨d,hd,hr,ha,hb⟩ := hc (2*B) (by omega) (by omega)
  exact banned (2*B-d) (by omega) (by omega) ha

theorem four_radius_subpower (t : ℕ) : ∀ᶠ N : ℕ in atTop, localRadius 4 N^t≤N := by
  filter_upwards [radius_subpower t] with N hN
  obtain ⟨A,hA,hf,hC⟩ := interval_local_basis N
  exact (Nat.pow_le_pow_left (least_radius ⟨radius_pos N,A,hA,hf,hC⟩) _).trans hN

end LTS142.Rulers
