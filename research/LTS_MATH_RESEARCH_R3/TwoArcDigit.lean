import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A one-dimensional cyclic alphabet designed for four-term progressions.
Even lifts occupy the larger arc and odd lifts the smaller one. -/
namespace LTS142.TwoArc

/-- A lift and its parity bit. Strict inequalities remove all boundary conventions. -/
def Digit (P z b : ℤ) : Prop :=
  (b=0 ∧ Even z ∧ -P<3*z ∧ 3*z<P) ∨
  (b=1 ∧ Odd z ∧ -2*P<9*z ∧ 9*z<2*P)

theorem digit_bounds {P z b : ℤ} (h : Digit P z b) :
    0≤b ∧ b≤1 ∧ -P<3*z ∧ 3*z<P ∧ (b=1 → -2*P<9*z ∧ 9*z<2*P) ∧ 2∣z-b := by
  rcases h with ⟨rfl,⟨t,ht⟩,hl,hu⟩|⟨rfl,⟨t,ht⟩,hl,hu⟩
  · exact ⟨by decide,by decide,hl,hu,by omega,⟨t,by omega⟩⟩
  · exact ⟨by decide,by decide,by omega,by omega,by intro _; exact ⟨hl,hu⟩,⟨t,by omega⟩⟩

/-- The two second differences are zero for an ordinary lifted progression.
The only other possible bit pattern has odd endpoints and even middle terms. -/
theorem digit_pattern {P x y z w a b c d : ℤ} (hP : Odd P)
    (hx : Digit P x a) (hy : Digit P y b) (hz : Digit P z c) (hw : Digit P w d)
    (h₁ : P∣x-2*y+z) (h₂ : P∣y-2*z+w) :
    (a+d=b+c ∧ x+z=2*y ∧ y+w=2*z) ∨ (a=1 ∧ d=1 ∧ b=0 ∧ c=0) := by
  obtain ⟨ha₀,ha₁,hxl,hxu,hxa,⟨u,hu⟩⟩ := digit_bounds hx
  obtain ⟨hb₀,hb₁,hyl,hyu,hyb,⟨v,hv⟩⟩ := digit_bounds hy
  obtain ⟨hc₀,hc₁,hzl,hzu,hzc,⟨s,hs⟩⟩ := digit_bounds hz
  obtain ⟨hd₀,hd₁,hwl,hwu,hwd,⟨t,ht⟩⟩ := digit_bounds hw
  obtain ⟨i,hi⟩ := h₁
  obtain ⟨j,hj⟩ := h₂
  have hp : 0<P := by omega
  have coeff {k u v w : ℤ} (he : u-2*v+w=P*k)
      (u₁ : -P<3*u) (u₂ : 3*u<P) (v₁ : -P<3*v) (v₂ : 3*v<P)
      (w₁ : -P<3*w) (w₂ : 3*w<P) : -1≤k ∧ k≤1 := by
    have hl : P*(-2)<P*k := by omega
    have hr : P*k<P*2 := by omega
    have := (mul_lt_mul_iff_right₀ hp).mp hl
    have := (mul_lt_mul_iff_right₀ hp).mp hr
    omega
  obtain ⟨hi₁,hi₂⟩ := coeff hi hxl hxu hyl hyu hzl hzu
  obtain ⟨hj₁,hj₂⟩ := coeff hj hyl hyu hzl hzu hwl hwu
  obtain ⟨q,hq⟩ := hP
  interval_cases i <;> interval_cases j <;> simp only [mul_neg_one,mul_zero,mul_one] at hi hj <;> omega

/-- One score works for every coordinate in the tensor construction. -/
def weight (P z b : ℤ) : ℤ := z^2+P^2*b

theorem digit_curvature {P x y z w a b c d : ℤ} (hP : Odd P)
    (hx : Digit P x a) (hy : Digit P y b) (hz : Digit P z c) (hw : Digit P w d)
    (h₁ : P∣x-2*y+z) (h₂ : P∣y-2*z+w) :
    (y-x)^2 ≤ weight P x a+weight P w d-weight P y b-weight P z c := by
  rcases digit_pattern hP hx hy hz hw h₁ h₂ with ⟨hbit,hxz,hyw⟩|⟨rfl,rfl,rfl,rfl⟩
  · have he := congrArg (fun z:ℤ => P^2*z) hbit
    have hz' : z=2*y-x := by omega
    have hw' : w=3*y-2*x := by omega
    rw [hz',hw']; unfold weight
    nlinarith only [he,sq_nonneg (y-x)]
  · obtain ⟨_,_,hx₁,hx₂,_,_⟩ := digit_bounds hx
    obtain ⟨_,_,hy₁,hy₂,_,_⟩ := digit_bounds hy
    obtain ⟨_,_,hz₁,hz₂,_,_⟩ := digit_bounds hz
    have bound (s B : ℤ) (lo : -B≤s) (hi : s≤B) : s^2≤B^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (show 0≤B+s by omega)]
    have hyb := bound (3*y) P (by omega) (by omega)
    have hzb := bound (3*z) P (by omega) (by omega)
    have hdb := bound (3*(y-x)) (2*P) (by omega) (by omega)
    unfold weight
    nlinarith only [hyb,hzb,hdb,sq_nonneg x,sq_nonneg w,sq_nonneg P]

end LTS142.TwoArc
