import Mathlib

/-!
Finite arithmetic behind the divisor-cover Fourier argument for Erdős 142.
The phase is measured in turns. The integer witness records the nearest
period, so the arc condition also applies to unreduced rational phases.
-/

namespace Erdos142DivisorArcs

/-- The closed arc with denominator d and half-width 1/(2m) in dθ. -/
def inArc (m d : ℕ) (θ : ℝ) : Prop :=
  ∃ a : ℤ, 2 * (m : ℝ) * |(d : ℝ) * θ - (a : ℝ)| ≤ 1

theorem inArc_multiple {m l d h : ℕ} {θ : ℝ}
    (hscale : l * h ≤ m) (hθ : inArc m d θ) :
    inArc l (d * h) θ := by
  obtain ⟨a, ha⟩ := hθ
  refine ⟨a * (h : ℤ), ?_⟩
  simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  have hr : (d : ℝ) * h * θ - (a : ℝ) * h =
      ((d : ℝ) * θ - (a : ℝ)) * h := by ring
  rw [hr, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) h)]
  have hscale' : (l : ℝ) * h ≤ m := by exact_mod_cast hscale
  calc
    2 * (l : ℝ) * (|(d : ℝ) * θ - (a : ℝ)| * h) =
        2 * ((l : ℝ) * h) * |(d : ℝ) * θ - (a : ℝ)| := by ring
    _ ≤ 2 * (m : ℝ) * |(d : ℝ) * θ - (a : ℝ)| := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale' (by norm_num))
        (abs_nonneg _)
    _ ≤ 1 := ha

/-- A certificate need only name a bounded cofactor for each denominator. -/
theorem outside_covered_arcs (V : Finset ℕ) {D m B : ℕ} {θ : ℝ}
    (cover : ∀ d, 1 ≤ d → d ≤ D → ∃ h ≤ B, d * h ∈ V)
    (outside : ∀ v ∈ V, ¬ inArc (m / B) v θ) :
    ∀ d, 1 ≤ d → d ≤ D → ¬ inArc m d θ := by
  intro d hd hdD hit
  obtain ⟨h, hB, hv⟩ := cover d hd hdD
  have hs : m / B * h ≤ m :=
    (Nat.mul_le_mul_left (m / B) hB).trans (Nat.div_mul_le_self m B)
  exact outside (d * h) hv (inArc_multiple hs hit)

end Erdos142DivisorArcs
