import RothGapScale
import CompleteStrictGap

namespace LTS142.Gap
open Finset Filter LTS142.Rulers

/-- At arbitrarily large dyadic logarithmic scales one of the m subdivisions
has a drop of h density bits, provided the total saving dominates log log. -/
theorem telescoping_drop (f : ℕ → ℕ) {m : ℕ} (hm : 0<m)
    (growth : ∀ c : ℕ, ∀ᶠ j : ℕ in atTop, c*(j+1)≤f (m*2^j)) (h J : ℕ) :
    ∃ j≥J, ∃ i<m, f ((m+i)*2^j)+h≤f ((m+i+1)*2^j) := by
  by_contra! none
  have one {j : ℕ} (hj : J≤j) {i : ℕ} (hi : i≤m) :
      f ((m+i)*2^j)≤f (m*2^j)+i*h := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step := none j hj i (by omega)
      have pre := ih (by omega)
      rw [Nat.succ_mul,←Nat.add_assoc]; omega
  have block {j : ℕ} (hj : J≤j) : f (m*2^(j+1))≤f (m*2^j)+m*h := by
    convert one (i:=m) hj (le_refl _) using 2 <;> ring
  have iter (n : ℕ) : f (m*2^(J+n))≤f (m*2^J)+n*(m*h) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have b := block (j:=J+n) (by omega)
      rw [Nat.succ_mul,←Nat.add_assoc]; omega
  let c := f (m*2^J)+m*h+1
  obtain ⟨K,hK⟩ := eventually_atTop.mp (growth c)
  have hi := iter K
  have lo := hK (J+K) (by omega)
  have mul := Nat.mul_le_mul_left c (show K+1≤J+K+1 by omega)
  dsimp only [c] at lo mul
  nlinarith only [hi,lo,mul,Nat.zero_le (K*f (m*2^J)),Nat.zero_le (m*h),Nat.zero_le K]

def RothThin : Prop := ∀ c : ℕ, ∀ᶠ X : ℕ in atTop,
    (Nat.log 2 X)^c*extrem 3 X≤X

/-- The only external input for the near-linear subsequence below is an
upper Roth density smaller than every negative log power. -/
theorem roth_bits_growth (thin : RothThin) {m : ℕ} (hm : 0<m) (c : ℕ) :
    ∀ᶠ j : ℕ in atTop, c*(j+1)≤densityBits 3 (2^(m*2^j)) := by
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
  have hr := (extremal_range (N:=X) (by dsimp [X]; positivity) (by decide : 2≤3)).1
  have cap : t^(2*c)≤ invDensity 3 X := (Nat.le_div_iff_mul_le hr).mpr bound
  have hx := (Nat.pow_le_pow_left ht (2*c)).trans cap
  rw [←pow_mul] at hx
  have hu := Nat.log_mono_right (b:=2) hx
  rw [Nat.log_pow (by decide : 1<2)] at hu
  change c*(j+1)≤Nat.log 2 (invDensity 3 X)
  have small := Nat.mul_le_mul_left c hj'
  nlinarith only [hu,small]

theorem roth_scale_saving {t T h : ℕ} (drop : densityBits 3 (2^t)+h≤densityBits 3 (2^T)) :
    2^h*(2^t)*extrem 3 (2^T)≤2*(2^T)*extrem 3 (2^t) := by
  let L := 2^t
  let X := 2^T
  let d := densityBits 3 L
  let D := densityBits 3 X
  obtain ⟨rL,hL⟩ := extremal_range (N:=L) (by dsimp [L]; positivity) (by decide : 2≤3)
  obtain ⟨rX,hX⟩ := extremal_range (N:=X) (by dsimp [X]; positivity) (by decide : 2≤3)
  have hu : 0< invDensity 3 X := Nat.div_pos hX rX
  have hp : 2^D≤ invDensity 3 X := Nat.pow_log_le_self 2 hu.ne'
  have hd : 2^(d+h)≤ invDensity 3 X := (Nat.pow_le_pow_right (by decide) drop).trans hp
  have hold := (Nat.le_div_iff_mul_le rX).mp hd
  rw [pow_add] at hold
  have hfloor := Nat.lt_pow_succ_log_self (by decide : 1<2) (invDensity 3 L)
  have hll : L<2^(d+1)*extrem 3 L := (Nat.div_lt_iff_lt_mul rL).mp hfloor
  rw [pow_succ] at hll
  have scale := Nat.mul_le_mul hll.le (le_refl (2^h*extrem 3 X))
  have fit := Nat.mul_le_mul_right (2*extrem 3 L) hold
  change 2^h*L*extrem 3 X≤2*X*extrem 3 L
  dsimp only [extrem] at *
  nlinarith only [scale,fit]

theorem dense_gap_window {L X G K : ℕ} (hl : 6≤L) (hG : 2*G≤extrem 3 L)
    (hr : 8*K*L*extrem 3 (2*X)≤X*extrem 3 L) (hc : 2*K*(2*L+1)≤X) (hfit : 2*L≤X)
    (a : ℕ) : K*(badWindow G a X).card≤X := by
  let B := (extrem 3 L+1)/2
  have hB : extrem 3 L≤2*B := by dsimp [B]; omega
  have hB' : 0<B := by have h := (extremal_range (N:=L) (by omega) (by decide : 2≤3)).1; dsimp [B,extrem]; omega
  have hf := strict_all (n:=L) (by omega) (by omega) (by omega)
  have hbudget : G+B≤extrem 4 L+1 := by dsimp [B]; omega
  have h := uniform_gap_bound (by omega : 0<L) hbudget a X
  have sub : extrem 3 (X+2*L)≤extrem 3 (2*X) := by
    simp only [extrem,Erdos142Ambient.official_r3_eq]; exact rothNumberNat.monotone (by omega)
  have pref := Nat.mul_le_mul_left B hc
  have save := Nat.mul_le_mul_left X hB
  have sub' := Nat.mul_le_mul_left (8*K*L) sub
  have full := Nat.mul_le_mul_left (2*K) h
  apply Nat.le_of_mul_le_mul_left (c:=2*B) _ (by positivity)
  nlinarith only [hr,sub',pref,save,full]

end LTS142.Gap
