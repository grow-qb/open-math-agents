import SlowModes
import FourierSplit

namespace Erdos142Fourier
open Finset Erdos142Arcs
variable {p : ℕ} [NeZero p] (χ : Character p)

theorem low_as_sum (U : Finset (ZMod p)) (c : ZMod p → ℂ) (x : ZMod p) :
    wave χ (low U c) x = ∑ j ∈ U, c j*χ.val (j*x) := by
  classical
  simp [wave, low, ite_mul, sum_ite_mem]

theorem stride_variation (U : Finset (ZMod p)) (c : ZMod p → ℂ) (Q : ℕ)
    (α γ : ℝ) (ha : 0≤α) (hc : ∀ j ∈ U, ‖c j‖≤α)
    (hγ : ∀ j ∈ U, ‖χ.val ((Q:ZMod p)*j)-1‖ ≤ γ)
    (x : ZMod p) (t r : ℤ) :
    ‖wave χ (low U c) (x+(Q:ZMod p)*t)-wave χ (low U c) (x+(Q:ZMod p)*r)‖ ≤
      (U.card:ℝ)*α*((t-r).natAbs:ℝ)*γ := by
  rw [low_as_sum,low_as_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ U, α*(((t-r).natAbs:ℝ)*γ) := by
      apply sum_le_sum; intro j hj
      rw [← mul_sub,Complex.norm_mul,char_difference]
      have he : j*(x+↑Q*↑t)-j*(x+↑Q*↑r) = ((t-r:ℤ):ZMod p)*(↑Q*j) := by push_cast; ring
      rw [he]
      apply mul_le_mul (hc _ hj) _ (norm_nonneg _) ha
      exact (char_int_variation χ _ _).trans (mul_le_mul_of_nonneg_left (hγ j hj) (by positivity))
    _ = _ := by simp; ring

theorem oscillation_constants {N D m₀ m Q α : ℝ}
    (hd : 0 < D) (h₀ : 0 < m₀) (hα : 0≤α)
    (hfloor : 10^9*Q*D^9*m ≤ N) (hwidth : N ≤ 2*D^4*m₀) :
    9*D^5*α*(3*m)*(8*Q/m₀) ≤ α/10^6 := by
  have h : 10^9*Q*D^5*m ≤ 2*m₀ := by
    apply le_of_mul_le_mul_left (a := D^4) _ (by positivity)
    nlinarith only [hfloor,hwidth]
  have ht := mul_le_mul_of_nonneg_right h hα
  field_simp
  nlinarith only [ht,mul_nonneg hα h₀.le]

theorem small_residual_constants {N p m L α s : ℝ} (hL : 0<L)
    (hm : 0<m) (hα : 0≤α) (hα1 : α≤1) (hs : 0≤s)
    (hp : p≤4*N) (hwin : N≤2*10^9*L*m) (hsmall : s≤α^2/(10^14*L)) :
    s*p/m ≤ α/10000 := by
  have hl := (le_div_iff₀ (show 0 < 10^14*L by positivity)).mp hsmall
  have h₁ : s*p ≤ s*(8*10^9*L*m) :=
    mul_le_mul_of_nonneg_left (by linarith only [hp,hwin]) hs
  have h₂ := mul_le_mul_of_nonneg_right hl hm.le
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα1 hα) hm.le
  apply (div_le_iff₀ hm).mpr
  nlinarith only [h₁,h₂,h₃,mul_nonneg hα hm.le]

end Erdos142Fourier
