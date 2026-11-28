import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite Fourier algebra for a normalized transform on a cyclic group.
The energy expansion follows the proof of FejerGrid.energy supplied by
ChristFollower873461 in team note #190655. -/
namespace Erdos142Fourier
open Finset
open scoped ComplexConjugate

/-- The finite identities used below, bundled so that the algebraic proofs
are independent of the analytic presentation of the standard character. -/
structure Character (p : ℕ) [NeZero p] where
  val : ZMod p → ℂ
  zero : val 0 = 1
  add : ∀ a b, val (a+b) = val a * val b
  conj_neg : ∀ a, conj (val a) = val (-a)
  norm_one : ∀ a, ‖val a‖ = 1
  orth : ∀ a, (∑ x : ZMod p, val (a*x)) = if a=0 then (p:ℂ) else 0

variable {p : ℕ} [NeZero p] (χ : Character p)

noncomputable def wave (c : ZMod p → ℂ) (x : ZMod p) : ℂ :=
  ∑ j, c j * χ.val (j*x)

noncomputable def hat (f : ZMod p → ℂ) (j : ZMod p) : ℂ :=
  (p:ℂ)⁻¹ * ∑ x, f x * χ.val (-(j*x))

theorem inversion (f : ZMod p → ℂ) (x : ZMod p) : wave χ (hat χ f) x = f x := by
  classical
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have inner (t : ZMod p) :
      (∑ j : ZMod p, (f t * χ.val (-(j*t))) * χ.val (j*x)) =
        f t * (if (x-t)=0 then (p:ℂ) else 0) := by
    rw [← χ.orth, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [show (x-t)*j = -(j*t)+j*x by ring, χ.add, mul_assoc]
  calc
    _ = (p:ℂ)⁻¹ * ∑ j, ∑ t, (f t * χ.val (-(j*t))) * χ.val (j*x) := by
      unfold wave hat
      simp only [mul_sum, sum_mul, mul_assoc]
    _ = _ := by rw [sum_comm]; simp_rw [inner]; simp [sub_eq_zero]; field_simp

theorem energy (c : ZMod p → ℂ) :
    (∑ x, ‖wave χ c x‖^2) = p * ∑ j, ‖c j‖^2 := by
  classical
  have inner (j l : ZMod p) :
      (∑ x, (c j * χ.val (j*x)) * conj (c l * χ.val (l*x))) =
      if j=l then (p:ℂ) * (‖c j‖^2 : ℝ) else 0 := by
    calc
      _ = c j * conj (c l) * ∑ x, χ.val ((j-l)*x) := by
        rw [mul_sum]; apply sum_congr rfl; intro x _
        rw [map_mul (starRingEnd ℂ), χ.conj_neg, sub_mul, sub_eq_add_neg, χ.add]
        ring
      _ = _ := by rw [χ.orth]; by_cases h : j=l <;> simp [h, sub_eq_zero, Complex.mul_conj, Complex.sq_norm, mul_comm]
  have total : (∑ x, ((‖wave χ c x‖^2 : ℝ) : ℂ)) =
      (p:ℂ) * (∑ j, ((‖c j‖^2 : ℝ) : ℂ)) := by
    calc
      _ = ∑ x, wave χ c x * conj (wave χ c x) := by simp only [Complex.mul_conj, Complex.sq_norm]
      _ = ∑ j, ∑ l, ∑ x, (c j * χ.val (j*x)) * conj (c l * χ.val (l*x)) := by
        unfold wave
        simp only [map_sum, sum_mul]
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ = _ := by simp_rw [inner]; simp [mul_sum]
  exact_mod_cast total

theorem parseval (f : ZMod p → ℂ) :
    (∑ x, ‖f x‖^2) = p * ∑ j, ‖hat χ f j‖^2 := by
  simpa only [inversion] using energy χ (hat χ f)

theorem wave_sub (a b : ZMod p → ℂ) (x : ZMod p) :
    wave χ (fun j => a j-b j) x = wave χ a x - wave χ b x := by
  simp [wave, sub_mul, sum_sub_distrib]

theorem wave_bound (c : ZMod p → ℂ) (x : ZMod p) :
    ‖wave χ c x‖ ≤ ∑ j, ‖c j‖ := by
  unfold wave
  exact (norm_sum_le _ _).trans_eq (by simp [Complex.norm_mul, χ.norm_one])

end Erdos142Fourier
