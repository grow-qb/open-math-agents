import PairKernel
import SpectralEstimate
import Mathlib.Algebra.Group.Units.Equiv

namespace Erdos142Fourier
open Finset

theorem spectral_change {ι : Type*} [Fintype ι]
    (u v w : Equiv.Perm ι) (a b : ι → ℂ) (s δ : ℝ)
    (hs : 0 ≤ s) (small : ∀ i, ‖a i-b i‖ ≤ s)
    (Ea : ∑ i, ‖a i‖^2 ≤ δ) (Eb : ∑ i, ‖b i‖^2 ≤ 4*δ) :
    ‖(∑ i, a (u i)*a (v i)*a (w i)) - ∑ i, b (u i)*b (v i)*b (w i)‖ ≤ 7*s*δ := by
  have tri (r t z : ℂ) : ‖r+t+z‖ ≤ ‖r‖+‖t‖+‖z‖ :=
    (norm_add_le _ _).trans (add_le_add_left (norm_add_le r t) _)
  let X := fun i => ‖a i-b i‖
  let A := fun i => ‖a i‖
  let B := fun i => ‖b i‖
  have hAA : ∑ i, (A i)^2 ≤ 1^2*δ := by simpa only [one_pow,one_mul] using Ea
  have hBB : ∑ i, (B i)^2 ≤ 2^2*δ := by norm_num; exact Eb
  have h₁ := modulated_sup_bound u v w X A A (by norm_num) (by norm_num) hs small
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hAA hAA
  have h₂ := modulated_sup_bound v u w X B A (by norm_num) (by norm_num) hs small
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hBB hAA
  have h₃ := modulated_sup_bound w u v X B B (by norm_num) (by norm_num) hs small
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hBB hBB
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, (X (u i)*A (v i)*A (w i) + X (v i)*B (u i)*A (w i) +
        X (w i)*B (u i)*B (v i)) := by
      apply sum_le_sum; intro i _
      have h : a (u i)*a (v i)*a (w i)-b (u i)*b (v i)*b (w i) =
          (a (u i)-b (u i))*a (v i)*a (w i) +
          (a (v i)-b (v i))*b (u i)*a (w i) +
          (a (w i)-b (w i))*b (u i)*b (v i) := by ring
      rw [h]
      simpa only [X,A,B,Complex.norm_mul] using tri
        ((a (u i)-b (u i))*a (v i)*a (w i))
        ((a (v i)-b (v i))*b (u i)*a (w i))
        ((a (w i)-b (w i))*b (u i)*b (v i))
    _ ≤ _ := by simp only [sum_add_distrib]; linarith only [h₁,h₂,h₃]

variable {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι]
variable (χ : Character p) (v : ι → ZMod p)

noncomputable def middlePerm (h₂ : IsUnit (2 : ZMod p)) (η : ZMod p) : Equiv.Perm (ZMod p) :=
  (h₂.unit.mulLeft.trans (Equiv.addRight η)).trans (Equiv.neg _)

omit [NeZero p] in
theorem middle_apply (h₂ : IsUnit (2 : ZMod p)) (η k : ZMod p) :
    middlePerm h₂ η k = -(2*k+η) := by
  change -(↑h₂.unit*k+η) = _
  rw [h₂.unit_spec]

theorem pair_waves (a b c : ZMod p → ℂ) :
    pairCount v (wave χ a) (wave χ b) (wave χ c) =
    (p:ℂ)*∑ η, (powerMass χ v η:ℂ) * ∑ k, a (k+(-η))*b (-(2*k+(-η)))*c k := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [pair_fourier χ v]
  simp_rw [phase_waves]
  rw [mul_sum]; apply sum_congr rfl; intro η _
  field_simp

theorem pair_change (hv : Function.Injective v) (h₂ : IsUnit (2:ZMod p))
    (a b : ZMod p → ℂ) (s δ : ℝ)
    (hs : 0≤s) (small : ∀ i, ‖a i-b i‖ ≤ s)
    (Ea : ∑ i, ‖a i‖^2 ≤ δ) (Eb : ∑ i, ‖b i‖^2 ≤ 4*δ) :
    ‖pairCount v (wave χ a) (wave χ a) (wave χ a) -
      pairCount v (wave χ b) (wave χ b) (wave χ b)‖ ≤
      (Fintype.card ι : ℝ)*p^2*(7*s*δ) := by
  have mode (η : ZMod p) :
      ‖(∑ k, a (k+η)*a (-(2*k+η))*a k) -
          ∑ k, b (k+η)*b (-(2*k+η))*b k‖ ≤ 7*s*δ := by
    simpa only [Equiv.coe_addRight, middle_apply, Equiv.refl_apply] using
      spectral_change (Equiv.addRight η) (middlePerm h₂ η) (Equiv.refl _) a b s δ hs small Ea Eb
  rw [pair_waves, pair_waves, ← mul_sub, Complex.norm_mul, Complex.norm_natCast, ← sum_sub_distrib]
  have ht : ∀ η, 0 ≤ powerMass χ v η := fun _ => sq_nonneg _
  calc
    _ ≤ p * ∑ η, powerMass χ v η*(7*s*δ) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p)
      apply (norm_sum_le _ _).trans
      apply sum_le_sum; intro η _
      rw [← mul_sub, Complex.norm_mul, Complex.norm_of_nonneg (ht η)]
      exact mul_le_mul_of_nonneg_left (mode (-η)) (ht η)
    _ = _ := by rw [← sum_mul, power_total χ v hv]; ring

end Erdos142Fourier
