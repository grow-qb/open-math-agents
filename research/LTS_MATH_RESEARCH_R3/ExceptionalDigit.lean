import TwoArcDigit

/-! The digit set in Elsholtz–Klahn–Lipnik, Conjecture 2.4. -/
namespace LTS142.Exceptional

def Allowed (q x : ℤ) : Prop := (0≤x ∧ x≤2*q) ∨ x=2*q+2

set_option maxHeartbeats 2400000 in
/-- Up to reversal there is only one non-liftable four-term progression. -/
theorem classify {q x y z w : ℤ} (hq : 3≤q)
    (hx : Allowed q x) (hy : Allowed q y) (hz : Allowed q z) (hw : Allowed q w)
    (h₁ : (4*q+1)∣x-2*y+z) (h₂ : (4*q+1)∣y-2*z+w) :
    (x+z=2*y ∧ y+w=2*z) ∨
    (x=3 ∧ y=2*q+2 ∧ z=0 ∧ w=2*q-1) ∨
    (w=3 ∧ z=2*q+2 ∧ y=0 ∧ x=2*q-1) := by
  obtain ⟨i,hi⟩ := h₁
  obtain ⟨j,hj⟩ := h₂
  unfold Allowed at hx hy hz hw
  have coeff {i a b c : ℤ} (he : a-2*b+c=(4*q+1)*i)
      (ha : 0≤a ∧ a≤2*q+2) (hb : 0≤b ∧ b≤2*q+2)
      (hc : 0≤c ∧ c≤2*q+2) : -1≤i ∧ i≤1 := by
    have hp : 0<4*q+1 := by omega
    have hl : (4*q+1)*(-2)<(4*q+1)*i := by omega
    have hu : (4*q+1)*i<(4*q+1)*2 := by omega
    have := (mul_lt_mul_iff_right₀ hp).mp hl
    have := (mul_lt_mul_iff_right₀ hp).mp hu
    omega
  obtain ⟨hi₁,hi₂⟩ := coeff hi (by omega) (by omega) (by omega)
  obtain ⟨hj₁,hj₂⟩ := coeff hj (by omega) (by omega) (by omega)
  interval_cases i <;> interval_cases j <;> simp only [mul_neg_one,mul_zero,mul_one] at hi hj <;> omega

def score (q x : ℤ) : ℤ := x^2+(4*q+1)^2*(x%2)

theorem curvature {q x y z w : ℤ} (hq : 3≤q)
    (hx : Allowed q x) (hy : Allowed q y) (hz : Allowed q z) (hw : Allowed q w)
    (h₁ : (4*q+1)∣x-2*y+z) (h₂ : (4*q+1)∣y-2*z+w) :
    (y-x)^2≤score q x+score q w-score q y-score q z := by
  rcases classify hq hx hy hz hw h₁ h₂ with ⟨h₁,h₂⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · have hxz : x ≡ z [ZMOD 2] := Int.modEq_iff_dvd.mpr ⟨z-y,by omega⟩
    have hyw : y ≡ w [ZMOD 2] := Int.modEq_iff_dvd.mpr ⟨w-z,by omega⟩
    have ht : x%2+w%2=y%2+z%2 := by change x%2=z%2 at hxz; change y%2=w%2 at hyw; omega
    have he := congrArg (fun b : ℤ => (4*q+1)^2*b) ht
    have hz' : z=2*y-x := by omega
    have hw' : w=3*y-2*x := by omega
    rw [hz',hw'] at he ⊢
    unfold score
    nlinarith only [he,sq_nonneg (y-x)]
  all_goals
    unfold score
    rw [show (2*q+2)%2=0 by omega,show (2*q-1)%2=1 by omega]
    norm_num
    nlinarith only [sq_nonneg q,hq]

end LTS142.Exceptional
