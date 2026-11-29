import UniformCounterexamples
import ManuscriptTransfer
namespace LTS142.Charts
open Filter Finset LTS142.Gap LTS142.ScaleLoss

noncomputable def inverseAt (k j : ℕ) := (2:ℝ)^j/(extrem k (2^j):ℝ)
noncomputable def shortfall (k j : ℕ) :=
  (2:ℝ)^j*(2*(extrem k (2^j):ℝ)-extrem k (2^(j+1)))/(extrem k (2^j):ℝ)^2

theorem inverse_step {k : ℕ} (hk : 2≤k) (j : ℕ) :
    shortfall k j/2≤ inverseAt k (j+1)-inverseAt k j ∧
    inverseAt k (j+1)-inverseAt k j≤shortfall k j := by
  let a : ℝ := extrem k (2^j)
  let b : ℝ := extrem k (2^(j+1))
  let m := (2:ℝ)^j
  have ap : 0<a := extrem_pos hk j
  have bp : 0<b := extrem_pos hk (j+1)
  have mono : a≤b := by dsimp [a,b]; exact_mod_cast scale_mono hk (M:=2^j) (by positivity) (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ j))
  have upper : b≤2*a := by
    have z:=ratio_height hk (M:=2^j) (by positivity) 1
    rw [pow_one,←pow_succ'] at z; dsimp [a,b]; exact_mod_cast z
  have num : 0≤m*(2*a-b) := mul_nonneg (by dsimp [m]; positivity) (sub_nonneg.mpr upper)
  have eq : inverseAt k (j+1)-inverseAt k j=m*(2*a-b)/(a*b) := by
    change 2^(j+1)/b-m/a=_; rw [pow_succ]; change m*2/b-m/a=_; field_simp
  rw [eq]; change (m*(2*a-b)/a^2)/2≤_ ∧ _≤m*(2*a-b)/a^2
  constructor
  · rw [div_div]; apply div_le_div_of_nonneg_left num (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left upper ap.le]
  · apply div_le_div_of_nonneg_left num (by positivity); nlinarith only [mul_le_mul_of_nonneg_left mono ap.le]

theorem inverse_grows {k : ℕ} (hk : 2≤k) (thin : LengthThin k) (T : ℕ) :
    ∀ᶠ j : ℕ in atTop, (T:ℝ)*(j+1)≤ inverseAt k j := by
  obtain ⟨K,hK⟩:=eventually_atTop.mp (thin 2)
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop (2*T+1)] with j hj hi
  have ld := hK (2^j) (hj.trans (show j≤2^j from Nat.lt_two_pow_self.le))
  rw [Nat.log_pow (by decide : 1<2)] at ld
  have jj : T*(j+1)≤j^2 := by nlinarith [Nat.mul_le_mul_right j (show 2*T+1≤j from hi)]
  have le := (Nat.mul_le_mul_right (extrem k (2^j)) jj).trans ld
  unfold inverseAt; apply (le_div_iff₀ (extrem_pos hk j)).mpr; exact_mod_cast le

theorem arbitrarily_large_shortfalls {k : ℕ} (hk : 2≤k) (thin : LengthThin k) (T J : ℕ) :
    ∃ j≥J, (T:ℝ)<shortfall k j := by
  by_contra! low
  have plateau (n : ℕ) : inverseAt k (J+n)≤ inverseAt k J+n*T := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step := (inverse_step hk (J+n)).2
      have cap := low (J+n) (by omega)
      rw [Nat.cast_succ]; change inverseAt k (J+n+1)≤_
      nlinarith only [ih,step,cap]
  obtain ⟨Q,hQ⟩ := exists_nat_gt (inverseAt k J+T+1)
  obtain ⟨K,all⟩:=eventually_atTop.mp (inverse_grows hk thin Q)
  have lo:=all (J+K) (by omega)
  have hi:=plateau K
  have ip : 0≤ inverseAt k J := div_nonneg (by positivity) (extrem_pos hk J).le
  have qT : (T:ℝ)≤Q := by linarith only [hQ,ip]
  have prod:=mul_le_mul_of_nonneg_left qT (Nat.cast_nonneg (α:=ℝ) K)
  have prodJ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) Q) (Nat.cast_nonneg (α:=ℝ) J)
  push_cast at lo; nlinarith only [lo,hi,hQ,prod,prodJ,Nat.cast_nonneg (α:=ℝ) T]
end LTS142.Charts
