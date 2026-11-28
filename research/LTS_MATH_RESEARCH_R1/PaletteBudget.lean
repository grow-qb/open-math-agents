import GridObstruction
import ExtremalSpectrum

namespace Erdos142Ambient
open Real Finset Erdos142Window

/-- A directly checkable budget for the deterministic grid in the
quantitative counting theorem. -/
theorem explicit_palette_budget {S : Finset ℕ} {N D : ℕ} (hN : 0<N) (hD : 2≤D)
    (hα : 64*density S N ≤ exp (-8*√(27+13*(D:ℝ)))) :
    let m := (stride D)*(10^9*D^9)
    (8*m)^2*S.card ≤ N*(rothNumberNat m)^2 := by
  let m := (stride D)*(10^9*D^9)
  have hm : 0<m := Nat.mul_pos (stride_pos D) (Nat.mul_pos (by decide) (pow_pos (by omega : 0<D) 9))
  have hmr : (0:ℝ)<m := by exact_mod_cast hm
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  have hl : log (m:ℝ) ≤ 27+13*(D:ℝ) := by
    apply (log_le_iff_le_exp hmr).mpr
    have h₂ : (2:ℝ)≤exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    have h₁ : (10:ℝ)^9≤exp 27 := by
      calc
        _ ≤ (exp 1)^27 := by
          have h₃ : (5/2:ℝ) ≤ exp 1 := by
            have hh := Real.exp_one_gt_d9
            linarith
          exact (show (10:ℝ)^9≤(5/2:ℝ)^27 by norm_num).trans (by gcongr)
        _ = _ := by rw [← exp_nat_mul]; norm_num
    have hpow : (loss D:ℝ) ≤ (2:ℝ)^(13*D) := by exact_mod_cast stride_loss_le_pow D
    have h₃ : (loss D:ℝ) ≤ exp (13*(D:ℝ)) := by
      apply hpow.trans
      calc
        _ ≤ (exp 1)^(13*D) := by gcongr
        _ = _ := by rw [← exp_nat_mul]; push_cast; ring_nf
    have he : (m:ℝ) = 10^9*(loss D:ℝ) := by dsimp [m,loss]; push_cast; ring
    rw [he,exp_add]
    exact mul_le_mul h₁ h₃ (by positivity) (exp_pos _).le
  have hs := Real.sqrt_le_sqrt hl
  have hlow := Behrend.roth_lower_bound (N:=m)
  have hsq : ((m:ℝ)*exp (-4*√(log (m:ℝ))))^2 ≤ (rothNumberNat m:ℝ)^2 := by gcongr
  have hα' : 64*density S N ≤ (exp (-4*√(log (m:ℝ))))^2 := by
    apply hα.trans
    rw [pow_two,← exp_add]; exact exp_le_exp.mpr (by linarith)
  have hden : (N:ℝ)*density S N = S.card := by unfold density; field_simp
  have hbound := mul_le_mul_of_nonneg_right hα' (show 0≤(N:ℝ)*m^2 by positivity)
  have hbound₂ := mul_le_mul_of_nonneg_left hsq hNr.le
  have hmul := congrArg (fun t : ℝ => t*(m:ℝ)^2) hden
  have hfinal : (8*(m:ℝ))^2*S.card ≤ (N:ℝ)*(rothNumberNat m:ℝ)^2 := by
    nlinarith only [hbound,hbound₂,hmul]
  exact_mod_cast hfinal

theorem explicit_grid_matching {S : Finset ℕ} {N D : ℕ} (hS : S⊆Icc 1 N)
    (hN : 0<N) (hD : 2≤D) (hα : 64*density S N ≤ exp (-8*√(27+13*(D:ℝ))))
    (hbad : N*(rothNumberNat N)^2 < S.card^3) :
    ∃ P⊆positiveFibers S (stride D) (N/((10^9*D^9)*stride D)), packing (stride D) P ∧ S.card<6*P.card :=
  restricted_linear_matching hS (stride_pos D) (by positivity) (explicit_palette_budget hN hD hα) hbad

end Erdos142Ambient
