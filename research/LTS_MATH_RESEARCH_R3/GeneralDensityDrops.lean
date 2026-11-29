import DensityDrops
import GeneralGapWindow

namespace LTS142.Gap
open Finset Filter LTS142.Rulers

def LengthThin (k : ℕ) : Prop := ∀ c : ℕ, ∀ᶠ X : ℕ in atTop,
    (Nat.log 2 X)^c*extrem k X≤X

/-- Superlogarithmic density decay forces arbitrarily many bits on the dyadic log scale. -/
theorem bits_growth {k : ℕ} (hk : 2≤k) (thin : LengthThin k) {m : ℕ} (hm : 0<m) (c : ℕ) :
    ∀ᶠ j : ℕ in atTop, c*(j+1)≤densityBits k (2^(m*2^j)) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (thin (2*c))
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop 1] with j hj hj'
  let t := m*2^j
  let X := 2^t
  have ht : 2^j≤t := Nat.le_mul_of_pos_left _ hm
  have hpow : j≤2^j := (Nat.lt_two_pow_self (n:=j)).le
  have htX : t≤X := (Nat.lt_two_pow_self (n:=t)).le
  have bound := hK X (by omega)
  have hlog : Nat.log 2 X=t := Nat.log_pow (by decide) _
  rw [hlog] at bound
  have hr := (extremal_range (N:=X) (by dsimp [X]; positivity) hk).1
  have cap : t^(2*c)≤ invDensity k X := (Nat.le_div_iff_mul_le hr).mpr bound
  have hx := (Nat.pow_le_pow_left ht (2*c)).trans cap
  rw [←pow_mul] at hx
  have hu := Nat.log_mono_right (b:=2) hx
  rw [Nat.log_pow (by decide : 1<2)] at hu
  change c*(j+1)≤Nat.log 2 (invDensity k X)
  have small := Nat.mul_le_mul_left c hj'
  nlinarith only [hu,small]

theorem scale_saving {k t T h : ℕ} (hk : 2≤k) (drop : densityBits k (2^t)+h≤densityBits k (2^T)) :
    2^h*(2^t)*extrem k (2^T)≤2*(2^T)*extrem k (2^t) := by
  let L := 2^t
  let X := 2^T
  let d := densityBits k L
  let D := densityBits k X
  obtain ⟨rL,hL⟩ := extremal_range (N:=L) (by dsimp [L]; positivity) hk
  obtain ⟨rX,hX⟩ := extremal_range (N:=X) (by dsimp [X]; positivity) hk
  have hu : 0< invDensity k X := Nat.div_pos hX rX
  have hp : 2^D≤ invDensity k X := Nat.pow_log_le_self 2 hu.ne'
  have hd : 2^(d+h)≤ invDensity k X := (Nat.pow_le_pow_right (by decide) drop).trans hp
  have hold := (Nat.le_div_iff_mul_le rX).mp hd
  rw [pow_add] at hold
  have hfloor := Nat.lt_pow_succ_log_self (by decide : 1<2) (invDensity k L)
  have hll : L<2^(d+1)*extrem k L := (Nat.div_lt_iff_lt_mul rL).mp hfloor
  rw [pow_succ] at hll
  have scale := Nat.mul_le_mul hll.le (le_refl (2^h*extrem k X))
  have fit := Nat.mul_le_mul_right (2*extrem k L) hold
  change 2^h*L*extrem k X≤2*X*extrem k L
  dsimp only [extrem] at *
  nlinarith only [scale,fit]

end LTS142.Gap
