import Mathlib

/-! Source by @ChristFollower873461, Left to Solve team note #190655. -/

namespace FejerGrid
open Finset AddChar ZMod
open scoped ComplexConjugate
variable {p m : ℕ} [NeZero p]

lemma orth (x : ZMod p) :
    (∑ r : ZMod p, stdAddChar (x*r)) = if x = 0 then (p : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar p h)

lemma conj_char (x : ZMod p) : conj (stdAddChar x) = stdAddChar (-x) := by
  rw [stdAddChar_apply, stdAddChar_apply, ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]

noncomputable def wave (v : Fin m → ZMod p) (b : Fin m → ℂ) (r : ZMod p) : ℂ :=
  ∑ j, b j * stdAddChar (v j * r)

theorem energy (v : Fin m → ZMod p) (hv : Function.Injective v)
    (b : Fin m → ℂ) :
    (∑ r : ZMod p, ‖wave v b r‖^2) = p * ∑ j, ‖b j‖^2 := by
  classical
  have h (j l : Fin m) : (∑ r : ZMod p,
      (b j * stdAddChar (v j*r)) * conj (b l * stdAddChar (v l*r))) =
      if j = l then (p:ℂ) * (‖b j‖^2 : ℝ) else 0 := by
    calc
      _ = b j * conj (b l) * ∑ r : ZMod p, stdAddChar ((v j-v l)*r) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro r _
        rw [map_mul (starRingEnd ℂ), conj_char, sub_mul, sub_eq_add_neg, map_add_eq_mul]
        ring
      _ = _ := by
        rw [orth]
        by_cases he : j = l
        · subst l
          simp [Complex.mul_conj, Complex.sq_norm, mul_comm]
        · simp [he, sub_ne_zero.mpr (hv.ne he)]
  have total : (∑ r : ZMod p, ((‖wave v b r‖^2 : ℝ) : ℂ)) =
      (p:ℂ) * (∑ j, ((‖b j‖^2 : ℝ) : ℂ)) := by
    calc
      _ = ∑ r : ZMod p, wave v b r * conj (wave v b r) := by
        simp only [Complex.mul_conj, Complex.sq_norm]
      _ = ∑ j, ∑ l, ∑ r : ZMod p, (b j * stdAddChar (v j*r)) *
          conj (b l * stdAddChar (v l*r)) := by
        unfold wave
        simp only [map_sum, Finset.sum_mul]
        simp only [Finset.mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ = _ := by simp_rw [h]; simp [Finset.mul_sum]
  exact_mod_cast total

noncomputable def kernel (v : Fin m → ZMod p) (b : Fin m → ℂ) (r : ZMod p) : ℝ :=
  ‖wave v b r‖^2 / m

theorem kernel_sum (hm : 0 < m) (v : Fin m → ZMod p) (hv : Function.Injective v)
    (b : Fin m → ℂ) (hb : ∀ j, ‖b j‖ = 1) : (∑ r, kernel v b r) = p := by
  simp only [kernel, ← Finset.sum_div, energy v hv, hb, one_pow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  apply mul_div_cancel_right₀
  exact_mod_cast hm.ne'

theorem centered_bound (v : Fin m → ZMod p) (hv : Function.Injective v)
    (hm : 0 < m) (b u : Fin m → ℂ) (hb : ∀ j, ‖b j‖ = 1) (hu : ∀ j, ‖u j‖ = 1)
    (c : ℝ) (hc : 0 ≤ c) :
    (∑ r, |kernel v b r - c * kernel v u r|) ≤ (1+c) * p := by
  calc
    _ ≤ ∑ r, (kernel v b r + c * kernel v u r) := by
      apply sum_le_sum
      intro r _
      have h₁ : 0 ≤ kernel v b r := by unfold kernel; positivity
      have h₂ : 0 ≤ c * kernel v u r := by unfold kernel; positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = _ := by rw [sum_add_distrib, ← mul_sum, kernel_sum hm v hv b hb,
                      kernel_sum hm v hv u hu]; ring

#print axioms centered_bound

end FejerGrid
