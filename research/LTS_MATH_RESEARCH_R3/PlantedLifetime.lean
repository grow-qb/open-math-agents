import RobustLifetime
import LeastLifetime
import OfficialMinor

namespace LTS142.Rulers
open Finset

theorem four_cap {N : ℕ} {A : Finset ℕ} (hA : A⊆Icc 1 N)
    (hf : (A:Set ℕ).IsAPOfLengthFree (4:ℕ)) : A.card≤Set.IsAPOfLengthFree.maxCard 4 N := by
  let C := {Finset.card T | (T : Finset ℕ) (_ : T⊆Icc 1 N)
    (_ : (T:Set ℕ).IsAPOfLengthFree (4:ℕ))}
  have hm : A.card∈C := ⟨A,hA,hf,rfl⟩
  apply le_csSup _ hm
  refine ⟨(Icc 1 N).card,?_⟩
  rintro k ⟨T,hT,_,rfl⟩
  exact card_le_card hT

theorem double_cap {M : ℕ} (hM : 0<M) :
    Set.IsAPOfLengthFree.maxCard 4 (2*M)≤2*Set.IsAPOfLengthFree.maxCard 4 M := by
  obtain ⟨A,hA,hf,hcard,_⟩ := Erdos142Ambient.official_extremizer (show 0<2*M by omega) (show 0<3 by decide)
  let L := A.filter (fun x => x≤M)
  let R := A.filter (fun x => M<x)
  let T := R.image (fun x => x-M)
  have hL : L⊆Icc 1 M := by
    intro x hx
    exact mem_Icc.mpr ⟨(mem_Icc.mp (hA (mem_filter.mp hx).1)).1,(mem_filter.mp hx).2⟩
  have hLf : (L:Set ℕ).IsAPOfLengthFree (4:ℕ) := by
    intro t ht h
    exact hf t (fun x hx => (mem_filter.mp (ht hx)).1) h
  have hT : T⊆Icc 1 M := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨ha,hh⟩ := mem_filter.mp hx
    have hx' := mem_Icc.mp (hA ha)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have up (y : ℕ) (hy : y∈T) : M+y∈A := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨ha,hh⟩ := mem_filter.mp hx
    simpa [Nat.add_sub_of_le hh.le] using ha
  have hTf : (T:Set ℕ).IsAPOfLengthFree (4:ℕ) := by
    apply (Erdos142Ambient.official_free_iff _ 4 (by decide)).mpr
    intro x d hd hall
    apply (Erdos142Ambient.official_free_iff _ 4 (by decide)).mp hf (M+x) d hd
    intro i hi
    simpa [add_assoc] using up _ (hall i hi)
  have hTc : T.card=R.card := by
    apply card_image_of_injOn
    intro x hx y hy he
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    change x-M=y-M at he
    omega
  have hcount : L.card+R.card=A.card := by
    simpa only [L,R,not_le] using A.card_filter_add_card_filter_not (p:=fun x => x≤M)
  have hl := four_cap hL hLf
  have hr := four_cap hT hTf
  change A.card=Set.IsAPOfLengthFree.maxCard 4 (2*M) at hcard
  omega

/-- A length N gadget lies in the first block, while a full length 2N
extremizer fits into [2N+1,4N]. This asymmetric version of Mapika's
separated implantation (Left to Solve PR 41722) retains half the
maximum cardinality of the full ambient interval. -/
theorem half_max_extension {N : ℕ} (hN : 0<N) (A : Finset ℕ) (hA : A⊆Icc 1 N)
    (hf : (A:Set ℕ).IsAPOfLengthFree (4:ℕ)) :
    ∃ Z⊇A, Z⊆Icc 1 (4*N) ∧ (Z:Set ℕ).IsAPOfLengthFree (4:ℕ) ∧
      Set.IsAPOfLengthFree.maxCard 4 (4*N)≤2*Z.card := by
  obtain ⟨E,hE,he,hm,_⟩ := Erdos142Ambient.official_extremizer (show 0<2*N by omega) (show 0<3 by decide)
  let T := E.image (fun x => 2*N+x)
  let Z := A∪T
  have tag (z : ℕ) (hz : z∈Z) : (z∈A ∧ z≤N) ∨ (z-2*N∈E ∧ 2*N<z ∧ z≤4*N) := by
    rcases mem_union.mp hz with ha|ht
    · exact Or.inl ⟨ha,(mem_Icc.mp (hA ha)).2⟩
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
      have hb := mem_Icc.mp (hE hv)
      exact Or.inr ⟨by simpa using hv,by omega,by omega⟩
  have hZ : Z⊆Icc 1 (4*N) := by
    intro x hx
    rcases tag x hx with ⟨ha,_⟩|⟨_,hl,hr⟩
    · have hb := mem_Icc.mp (hA ha)
      exact mem_Icc.mpr ⟨hb.1,by omega⟩
    · exact mem_Icc.mpr ⟨by omega,hr⟩
  have hZf : (Z:Set ℕ).IsAPOfLengthFree (4:ℕ) := by
    apply (Erdos142Ambient.official_free_iff _ 4 (by decide)).mpr
    intro a d hd hall
    have key (i : ℕ) (hi : i<4) := tag _ (hall i hi)
    have k₀ := key 0 (by decide)
    have k₁ := key 1 (by decide)
    have k₂ := key 2 (by decide)
    have k₃ := key 3 (by decide)
    simp only [zero_mul,one_mul,add_zero] at k₀ k₁
    by_cases hlow : a+3*d≤N
    · apply (Erdos142Ambient.official_free_iff _ 4 (by decide)).mp hf a d hd
      intro i hi
      have hle := Nat.mul_le_mul_right d (show i≤3 by omega)
      exact ((key i hi).resolve_right (by rintro ⟨_,hh,_⟩; omega)).1
    by_cases hhigh : 2*N<a
    · apply (Erdos142Ambient.official_free_iff _ 4 (by decide)).mp he (a-2*N) d hd
      intro i hi
      have hh := ((key i hi).resolve_left (by rintro ⟨_,hh⟩; omega)).1
      have ee : a-2*N+i*d=a+i*d-2*N := by omega
      rw [ee]; exact hh
    omega
  have hc : T.card=E.card := card_image_of_injective _ (add_right_injective _)
  have he' : E.card≤Z.card := by
    rw [← hc]; exact card_le_card subset_union_right
  have hdouble := double_cap (show 0<2*N by omega)
  change E.card=Set.IsAPOfLengthFree.maxCard 4 (2*N) at hm
  rw [show 2*(2*N)=4*N by omega] at hdouble
  exact ⟨Z,subset_union_left,hZ,hZf,by omega⟩

theorem half_max_robust_lifetime {N : ℕ} (hN : 0<N) :
    ∃ Z⊆Icc 1 (4*N), (Z:Set ℕ).IsAPOfLengthFree (4:ℕ) ∧
      Set.IsAPOfLengthFree.maxCard 4 (4*N)≤2*Z.card ∧
      ∀ m q : ℕ, 0<m → (2*q+2)*(8*(radius N*m)+1)≤N →
      ∀ F : Finset ℕ, F.card≤q →
        ((q:ℝ)+1)*(m:ℝ)^3≤∑ x∈Z \ F, lifetime (Z \ F) x := by
  obtain ⟨A,hA,hf,hU⟩ := interval_robust_lifetime N
  obtain ⟨Z,hAZ,hZ,hZf,hcap⟩ := half_max_extension hN A hA hf
  refine ⟨Z,hZ,hZf,hcap,?_⟩
  intro m q hm hh F hF
  exact hU m q hm hh F _ hF (fun _ hx => mem_sdiff.mpr ⟨hAZ (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩) _ (lifetime_admissible _)

end LTS142.Rulers
