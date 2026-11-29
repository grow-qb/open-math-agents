import CumulativeDeficits
namespace LTS142.Charts
open Filter Finset LTS142.Gap LTS142.ScaleLoss

def dominated (f g : ℕ → ℝ) : Prop := ∀ T : ℕ, ∀ᶠ m : ℕ in atTop, (T:ℝ)*f m≤g m

theorem inverse_order (m T : ℕ) : (T:ℝ)*inverseAt 4 m≤ inverseAt 3 m ↔ T*extrem 3 (2^m)≤extrem 4 (2^m) := by
  unfold inverseAt
  have a:=extrem_pos (by decide : 2≤3) m; have b:=extrem_pos (by decide : 2≤4) m
  have pos : (0:ℝ)<2^m := by positivity
  rw [←mul_div_assoc,div_le_div_iff₀ b a]
  rw [show (T:ℝ)*2^m*extrem 3 (2^m)=2^m*((T:ℝ)*extrem 3 (2^m)) by ring,mul_le_mul_iff_right₀ pos]
  exact_mod_cast Iff.rfl

theorem dyadic_historical : ratioDiverges (fun _ => True) ↔ dominated (inverseAt 4) (inverseAt 3) := by
  constructor
  · intro h T; obtain ⟨L,all⟩:=h T
    filter_upwards [eventually_ge_atTop L] with m hm
    exact (inverse_order m T).mpr (all _ (hm.trans Nat.lt_two_pow_self.le) (by positivity) trivial)
  intro h T; obtain ⟨L,all⟩:=eventually_atTop.mp (h (2*T))
  refine ⟨2^L,?_⟩; intro N hn pos _
  let m := Nat.log 2 N
  have ml : L≤m := by simpa [m,Nat.log_pow (by decide : 1<2)] using Nat.log_mono_right (b:=2) hn
  have hd := (inverse_order m (2*T)).mp (all m ml)
  have sml := Nat.pow_log_le_self 2 pos.ne'
  have big := (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le
  change N≤2^(m+1) at big; rw [pow_succ'] at big
  have three := (scale_mono (by decide : 2≤3) pos big).trans (by simpa using ratio_height (by decide : 2≤3) (M:=2^m) (by positivity) 1 : extrem 3 (2*2^m)≤2*extrem 3 (2^m))
  have four := scale_mono (by decide : 2≤4) (M:=2^m) (by positivity) sml
  exact (Nat.mul_le_mul_left T three).trans ((show T*(2*extrem 3 (2^m))=(2*T)*extrem 3 (2^m) by ring) ▸ hd.trans four)

theorem comparison_transfer {f g u v : ℕ → ℝ}
    (left : ∀ᶠ m in atTop, f m≤2*u m ∧ u m≤2*f m)
    (right : ∀ᶠ m in atTop, g m≤2*v m ∧ v m≤2*g m) :
    dominated f g ↔ dominated u v := by
  constructor <;> intro h T
  · filter_upwards [left,right,h (4*T)] with m A B C
    have le := mul_le_mul_of_nonneg_left A.2 (Nat.cast_nonneg (α:=ℝ) T)
    push_cast at C; linarith only [le,B.1,C]
  · filter_upwards [left,right,h (4*T)] with m A B C
    have le := mul_le_mul_of_nonneg_left A.1 (Nat.cast_nonneg (α:=ℝ) T)
    push_cast at C; linarith only [le,B.2,C]

theorem rare_scale_iff (h3 : LengthThin 3) (h4 : LengthThin 4) (b : ℕ) :
    ((fun N : ℕ => (extrem 3 N:ℝ)) =o[atTop] (fun N : ℕ => (extrem 4 N:ℝ))) ↔
    dominated (fun m => largeDeficits 4 m ((m:ℝ)^b)) (fun m => largeDeficits 3 m ((m:ℝ)^b)) :=
  ratio_iff_littleO.symm.trans (dyadic_historical.trans (comparison_transfer
    (rare_deficits_capture (by decide) h4 b) (rare_deficits_capture (by decide) h3 b)))
end LTS142.Charts
