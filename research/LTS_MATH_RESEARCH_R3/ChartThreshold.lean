import SyndeticCharts
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LTS142.Charts
open Finset LTS142.Gap LTS142.ScaleLoss

theorem square_large {k j : ℕ} (hk : 3≤k) (hj : 128≤j) : 2^j≤(extrem k (2^j))^2 := by
  have jR : (128:ℝ)≤j := by exact_mod_cast hj
  have l2 : (1/2:ℝ)≤Real.log 2 := by linarith only [Real.log_two_gt_d9]
  let z := (j:ℝ)*Real.log 2
  have zge : 64≤z := (by dsimp [z]; nlinarith only [mul_le_mul jR l2 (by norm_num : (0:ℝ)≤1/2) (by positivity : (0:ℝ)≤j)])
  have rt := Real.sq_sqrt (show 0≤z by linarith)
  have rpos := Real.sqrt_nonneg z
  have eight : 8≤Real.sqrt z := by nlinarith only [rt,rpos,zge]
  have est : 4*Real.sqrt z≤z/2 := by nlinarith only [mul_nonneg rpos (sub_nonneg.mpr eight),rt]
  have lossbound := loss_budget hk j
  change z-Real.log (extrem k (2^j))≤4*Real.sqrt z at lossbound
  have pos := extrem_pos (show 2≤k by omega) j
  have h : (2:ℝ)^j≤(extrem k (2^j):ℝ)^2 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]; change z≤(2:ℝ)*Real.log (extrem k (2^j))
    linarith only [lossbound,est]
  exact_mod_cast h

theorem ratio_height {k M : ℕ} (hk : 2≤k) (hm : 0<M) (h : ℕ) :
    extrem k (2^h*M)≤2^h*extrem k M := by
  induction h with
  | zero => simp
  | succ h ih =>
    have s := subadditive (M:=2^h*M) (N:=2^h*M) hk (by positivity)
    rw [pow_succ,show 2^h*2*M=2^h*M+2^h*M by ring]; nlinarith only [s,ih]

theorem scale_mono {k M N : ℕ} (hk : 2≤k) (hm : 0<M) (h : M≤N) : extrem k M≤extrem k N := by
  obtain ⟨A,sub,free,he,_⟩ := Erdos142Ambient.official_extremizer hm (show 0<k-1 by omega)
  rw [show k-1+1=k by omega] at free he
  rw [show extrem k M=A.card from he.symm]
  exact LTS142.Rulers.length_cap (fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (sub hx)).1,le_trans (mem_Icc.mp (sub hx)).2 h⟩) free

end LTS142.Charts
