import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

namespace Erdos142Direct

/-- The final numerical implication at a fixed prime. A and M are raw
window-weighted double sums. T counts the nonzero integer frames. -/
theorem quantitative_count_of_small {N p m L α δ s T A M : ℝ}
    (hN : 0 < N) (hp : 2*N ≤ p ∧ p ≤ 4*N) (hm : 0 ≤ m) (hL : 0 < L)
    (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hden : α ≤ 4*δ)
    (hsize : 10^13*L ≤ α^2*N) (hwin : N ≤ (2*10^9)*L*m)
    (hmodel : δ^3*m*p/10 ≤ M)
    (herror : M-A ≤ 7*δ*s*p^2)
    (hdiag : A ≤ T+δ*p) (hsmall : s ≤ α^2/(10^14*L)) :
    α^3*N^2 / (10^12*L) ≤ T := by
  have hp0 : 0 ≤ p := by linarith [hp.1]
  have h₂ : α^2 ≤ (4*δ)^2 := by gcongr
  have h₃ : α^3 ≤ (4*δ)^3 := by gcongr
  have h₄ : α^2*N ≤ (4*δ)^2*((2*10^9)*L*m) := by gcongr
  have hd : 200 ≤ δ^2*m := by
    apply le_of_mul_le_mul_left (a := (32*10^9)*L) _ (by positivity)
    nlinarith only [hsize, h₄, hL]
  have hsL : s*(10^14*L) ≤ α^2 :=
    (le_div_iff₀ (by positivity : (0:ℝ) < 10^14*L)).mp hsmall
  have hsbound : (s*(10^14*L))*p ≤ (4*δ)^2*(4*((2*10^9)*L*m)) := by
    apply mul_le_mul (hsL.trans h₂) _ hp0 (sq_nonneg _)
    linarith only [hp.2,hwin]
  have hsp : 700*s*p ≤ δ^2*m := by
    apply le_of_mul_le_mul_left (a := 10^14*L) _ (by positivity)
    have hx := mul_le_mul_of_nonneg_left hsbound (by norm_num : (0:ℝ) ≤ 700)
    nlinarith only [hx, mul_nonneg hL.le (mul_nonneg (sq_nonneg δ) hm)]
  have htr := mul_le_mul_of_nonneg_right hsp (mul_nonneg hδ hp0)
  have hmain := mul_le_mul_of_nonneg_right hd (mul_nonneg hδ hp0)
  have hpos : 0 ≤ δ^3*m*p := by positivity
  have hT : δ^3*m*p ≤ 12*T := by nlinarith only [htr,hmain,hmodel,herror,hdiag,hpos]
  have hlow : α^3*N*N ≤ (4*δ)^3 * ((2*10^9)*L*m) * (p/2) := by
    have hn : N ≤ p/2 := by linarith only [hp.1]
    gcongr
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 10^12*L)).mpr
  have hscaled := mul_le_mul_of_nonneg_right hT hL.le
  have hT0 : 0 ≤ T := by
    have hx : 0 ≤ δ^3*m*p := by positivity
    linarith only [hx,hT]
  nlinarith only [hlow,hscaled,mul_nonneg hT0 hL.le]

end Erdos142Direct
