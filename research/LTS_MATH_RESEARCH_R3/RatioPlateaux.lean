import MesoscopicMajorArcs
namespace LTS142.Charts
open Finset LTS142.Gap LTS142.ScaleLoss

noncomputable def cubicScore (N : ℕ) :=
  3*Real.log (extrem 4 N)-Real.log N-2*Real.log (extrem 3 N)

theorem dyadic_score (j : ℕ) : cubicScore (2^j)=2*loss 3 j-3*loss 4 j := by
  simp only [cubicScore,loss,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]; ring

theorem score_increment (a h : ℕ) :
    |cubicScore (2^(a+h))-cubicScore (2^a)|≤3*(Real.log 2+4*Real.sqrt ((h:ℝ)*Real.log 2)) := by
  rw [dyadic_score,dyadic_score,abs_le]
  have l3 := loss_mono (by decide : 2≤3) (Nat.le_add_right a h)
  have l4 := loss_mono (by decide : 2≤4) (Nat.le_add_right a h)
  have u3 := product_loss (by decide : 3≤3) a h
  have u4 := product_loss (by decide : 3≤4) a h
  constructor <;> linarith only [l3,l4,u3,u4]

theorem half_length_score {X Y : ℕ} (hx : 0<X) (lo : X≤Y) (hi : Y≤2*X) :
    cubicScore Y-3*Real.log 2≤cubicScore X := by
  have r4 := (scale_mono (by decide : 2≤4) (hx.trans_le lo) hi).trans
    (by simpa using ratio_height (by decide : 2≤4) hx 1 : extrem 4 (2*X)≤2*extrem 4 X)
  have e3 := scale_mono (by decide : 2≤3) hx lo
  have pos (k : ℕ) (hk : 2≤k) : (0:ℝ)<extrem k X := by
    have one := extrem_pos hk 0
    have mono := scale_mono hk (M:=2^0) (N:=X) (by decide) (by simpa only [pow_zero] using (show 1≤X by omega))
    exact one.trans_le (by exact_mod_cast mono)
  have rl := Real.log_le_log (pos 3 (by decide)) (by exact_mod_cast e3 : (extrem 3 X:ℝ)≤extrem 3 Y)
  have pl := (pos 4 (by decide)).trans_le (by exact_mod_cast scale_mono (by decide : 2≤4) hx lo : (extrem 4 X:ℝ)≤extrem 4 Y)
  have rh := Real.log_le_log pl (by exact_mod_cast r4 : (extrem 4 Y:ℝ)≤2*extrem 4 X)
  rw [Real.log_mul (by norm_num) (pos 4 (by decide)).ne'] at rh
  have lens := Real.log_le_log (by exact_mod_cast hx : (0:ℝ)<X) (by exact_mod_cast lo : (X:ℝ)≤Y)
  unfold cubicScore; linarith only [rl,rh,lens]
end LTS142.Charts
