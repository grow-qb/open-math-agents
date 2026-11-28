import FiniteSpectrum
import ArcCard
import GlobalMass

namespace Erdos142Fourier
open Finset
open scoped ComplexConjugate
variable {p : ℕ} [NeZero p] (χ : Character p)

noncomputable def low (U : Finset (ZMod p)) (c : ZMod p → ℂ) (j : ZMod p) :=
  if j∈U then c j else 0
noncomputable def high (U : Finset (ZMod p)) (c : ZMod p → ℂ) (j : ZMod p) :=
  if j∈U then 0 else c j

theorem split_wave (U : Finset (ZMod p)) (f : ZMod p → ℂ) (x : ZMod p) :
    wave χ (low U (hat χ f)) x + wave χ (high U (hat χ f)) x = f x := by
  rw [← inversion χ f x]
  conv_lhs => unfold wave
  rw [← sum_add_distrib]
  unfold wave
  apply sum_congr rfl
  intro i _
  by_cases hi : i∈U <;> simp [low,high,hi]

theorem hat_conj (f : ZMod p → ℝ) (j : ZMod p) :
    conj (hat χ (fun x => (f x:ℂ)) j) = hat χ (fun x => (f x:ℂ)) (-j) := by
  simp [hat,map_sum,χ.conj_neg,neg_mul]

theorem real_wave (c : ZMod p → ℂ) (hc : ∀ i, conj (c i) = c (-i)) (x : ZMod p) :
    ((wave χ c x).re:ℂ) = wave χ c x := by
  apply Complex.conj_eq_iff_re.mp
  unfold wave
  simp only [map_sum,map_mul,hc,χ.conj_neg,← neg_mul]
  exact Equiv.sum_comp (Equiv.neg _) (fun j => c j*χ.val (j*x))

theorem real_low (U : Finset (ZMod p)) (hu : ∀ j, -j∈U ↔ j∈U) (f : ZMod p → ℝ) (x : ZMod p) :
    ((wave χ (low U (hat χ fun t => (f t:ℂ))) x).re:ℂ) =
      wave χ (low U (hat χ fun t => (f t:ℂ))) x := by
  apply real_wave; intro j
  by_cases hj : j∈U <;> simp [low,hu,hj,hat_conj]

theorem hat_l1 (f : ZMod p → ℂ) (j : ZMod p) :
    ‖hat χ f j‖ ≤ (∑ x, ‖f x‖)/(p:ℝ) := by
  unfold hat
  rw [← div_eq_inv_mul, Complex.norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  exact (norm_sum_le _ _).trans_eq (by simp [Complex.norm_mul,χ.norm_one])

theorem high_energy (U : Finset (ZMod p)) (c : ZMod p → ℂ) :
    ∑ j, ‖high U c j‖^2 ≤ ∑ j, ‖c j‖^2 := by
  apply sum_le_sum; intro i _
  by_cases h : i∈U <;> simp [high,h]

theorem model_energy (a h : ZMod p → ℂ) (δ : ℝ)
    (ha : ∑ j, ‖a j‖^2 ≤ δ) (hh : ∑ j, ‖h j‖^2 ≤ δ) :
    ∑ j, ‖a j-h j‖^2 ≤ 4*δ := by
  have h₁ : (∑ j, ‖a j-h j‖^2) ≤ ∑ j, (2*‖a j‖^2+2*‖h j‖^2) := by
    apply sum_le_sum; intro i _
    have tri := norm_sub_le (a i) (h i)
    have sq : ‖a i-h i‖^2 ≤ (‖a i‖+‖h i‖)^2 := by gcongr
    nlinarith only [sq,sq_nonneg (‖a i‖-‖h i‖)]
  simp only [sum_add_distrib, ← mul_sum] at h₁
  linarith

theorem modes_neg (D m₀ : ℕ) (j : ZMod p) :
    -j ∈ Erdos142Arcs.modes D m₀ ↔ j ∈ Erdos142Arcs.modes D m₀ := by
  have ball_sym (x : ZMod p) (r : ℕ) :
      -x ∈ Erdos142Arcs.ball r ↔ x ∈ Erdos142Arcs.ball r := by
    by_cases h : x=0
    · simp [h]
    · have : NeZero x := ⟨h⟩
      simp only [Erdos142Arcs.ball,mem_filter,mem_univ,true_and,ZMod.val_neg_of_ne_zero]
      have hh := ZMod.val_lt x
      omega
  simp only [Erdos142Arcs.modes,mem_biUnion,mem_filter,mem_univ,true_and,mul_neg,ball_sym]

end Erdos142Fourier
