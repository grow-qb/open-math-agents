import Mathlib

/-! Finite weighted cubic estimate used to sum the dyadic boundary shells. -/

namespace Erdos142SpectralMass

open Finset

/-- Polynomial form of the weighted cubic mean inequality. -/
theorem weighted_cubic {ι : Type*} (I : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hx : ∀ i ∈ I, 0 ≤ x i)
    (positive : 0 < ∑ i ∈ I, w i) :
    (∑ i ∈ I, w i*x i)^3 ≤ (∑ i ∈ I, w i)^2 * ∑ i ∈ I, w i*x i^3 := by
  let W := ∑ i ∈ I, w i
  let A := ∑ i ∈ I, w i*x i
  have hW : 0 < W := positive
  have hA : 0 ≤ A := sum_nonneg fun i hi => mul_nonneg (hw i hi) (hx i hi)
  have moment : 0 ≤ ∑ i ∈ I, w i*(W*x i-A)^2*(W*x i+2*A) := by
    apply sum_nonneg
    intro i hi
    exact mul_nonneg (mul_nonneg (hw i hi) (sq_nonneg _))
      (add_nonneg (mul_nonneg hW.le (hx i hi)) (by positivity))
  have identity : (∑ i ∈ I, w i*(W*x i-A)^2*(W*x i+2*A)) =
      W^3*(∑ i ∈ I, w i*x i^3) - W*A^3 := by
    calc
      _ = ∑ i ∈ I, (W^3*(w i*x i^3) - (3*W*A^2)*(w i*x i) + (2*A^3)*w i) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
        change W^3*(∑ i ∈ I, w i*x i^3) - 3*W*A^2*A + 2*A^3*W = _
        ring
  rw [identity] at moment
  change A^3 ≤ W^2*(∑ i ∈ I, w i*x i^3)
  refine le_of_mul_le_mul_left (a := W) ?_ hW
  nlinarith only [moment]

end Erdos142SpectralMass
