import ProgressionBridge
import PopularSteps
import RothConsequence

namespace Erdos142Ambient
open Finset

theorem official_three_free (S : Finset ℕ) :
    (S:Set ℕ).IsAPOfLengthFree 3 ↔ ThreeAPFree (S:Set ℕ) := by
  rw [show (3:ℕ∞)=(3:ℕ) by rfl,official_free_iff _ 3 (by decide)]
  constructor
  · intro h x hx y hy z hz hmid
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl|hl
    · apply h x (y-x) (by omega)
      intro i hi
      interval_cases i
      · simpa using hx
      · simpa [show x+(y-x)=y by omega] using hy
      · simpa [show x+2*(y-x)=z by omega] using hz
    · apply h z (y-z) (by omega)
      intro i hi
      interval_cases i
      · simpa using hz
      · simpa [show z+(y-z)=y by omega] using hy
      · simpa [show z+2*(y-z)=x by omega] using hx
  · intro h x d hd hh
    have hx : x∈S := by simpa using hh 0 (by decide)
    have hy : x+d∈S := by simpa using hh 1 (by decide)
    have hz : x+2*d∈S := hh 2 (by decide)
    have he := h hx hy hz (by omega)
    omega

theorem roth_interval_eq (N : ℕ) : addRothNumber (Icc 1 N) = rothNumberNat N := by
  have he : Icc 1 N=Ico 1 (N+1) := by ext n; simp
  rw [he,addRothNumber_Ico]; simp

/-- The finite maximum used by Erdős #142 at k=3 is exactly Mathlib's
Roth number, including the case N=0. -/
theorem official_r3_eq (N : ℕ) : Set.IsAPOfLengthFree.maxCard 3 N = rothNumberNat N := by
  let C := {Finset.card S | (S : Finset ℕ) (_ : S⊆Icc 1 N) (_ : (S:Set ℕ).IsAPOfLengthFree (3:ℕ))}
  change sSup C=_
  obtain ⟨S,hS,hc,hf⟩ := interval_extremizer N
  have hmem : (rothNumberNat N:ℕ)∈C := ⟨S,hS,(official_three_free S).mpr hf,hc⟩
  have hub : ∀ s∈C,s≤rothNumberNat N := by
    rintro s ⟨T,hT,hfree,rfl⟩
    exact ((official_three_free T).mp hfree).le_addRothNumber hT |>.trans_eq (roth_interval_eq N)
  exact le_antisymm (csSup_le ⟨_,hmem⟩ hub) (le_csSup ⟨_,hub⟩ hmem)

/-- Exact four-free predicate of the active reduction. -/
theorem official_matching_alternative (S : Finset ℕ) (N D : ℕ) (hS : S⊆Icc 1 N)
    (hD : 2≤D) (h4 : (S:Set ℕ).IsAPOfLengthFree 4)
    (hsz : 10^13*(loss D:ℝ) ≤ (density S N)^2*N) :
    let α := density S N
    let K := N/(10^9*loss D)
    3*α^2*K/4000 ≤ ((goodSteps S (Erdos142Window.stride D) K (α^3*N/4000)).card:ℝ) ∨
      ∀ p (hp : p.Prime), 2*N<p → p<4*N → witness S N D p hp α (α^2/(10^14*(loss D:ℝ))) :=
  matching_alternative S N D hS hD ((official_four_free S).mp h4) hsz

end Erdos142Ambient
