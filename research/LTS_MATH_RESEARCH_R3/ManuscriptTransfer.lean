import ManuscriptInterface

namespace LTS142.PublishedDensity
open Filter LTS142.Gap

/-- Arbitrarily many logarithmic powers, with an arbitrarily prescribed
constant, follow from the published quantitative density estimate. -/
theorem real_log_saving {k : ℕ} (hk : 2≤k) (input : QuantitativeDensityBound k)
    (d : ℕ) {U : ℝ} (hU : 0<U) :
    ∀ᶠ N : ℕ in atTop, U*(Real.log N)^d*(extrem k N:ℝ)≤N := by
  obtain ⟨C,c,η,hC,hc,hη,estimate⟩ := input
  have grow := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventual_loglog_power hη (((d:ℝ)+1)/c),
    grow.eventually_ge_atTop (max 2 (U*C)),eventually_ge_atTop 3] with N hpow hlog hN
  let z := Real.log N
  let y := Real.log z
  change max 2 (U*C)≤z at hlog
  have zp : 0<z := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) ((le_max_left 2 _).trans hlog)
  have yp : 0<y := Real.log_pos ((by norm_num : (1:ℝ)<2).trans_le ((le_max_left 2 _).trans hlog))
  have exponent : ((d:ℝ)+1)*y ≤ c*y^(1+η) := by
    have u := (div_le_iff₀ hc).mp hpow
    change (d:ℝ)+1≤y^η*c at u
    rw [add_comm (1:ℝ),Real.rpow_add_one yp.ne']
    nlinarith only [mul_le_mul_of_nonneg_right u yp.le]
  have ez : Real.exp (((d:ℝ)+1)*y)=z^(d+1) := by
    rw [←Nat.cast_add_one,Real.exp_nat_mul,Real.exp_log zp]
  have decay : Real.exp (-c*y^(1+η))≤(z^(d+1))⁻¹ := by
    rw [neg_mul,Real.exp_neg,←ez]
    exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr exponent)
  have est := estimate N hN
  rw [same_extremum hk (by omega)] at est
  change (extrem k N:ℝ)≤C*N*Real.exp (-c*y^(1+η)) at est
  have step := est.trans (mul_le_mul_of_nonneg_left decay (by positivity))
  have pos : 0<z^(d+1) := pow_pos zp _
  rw [←div_eq_mul_inv] at step
  have v := (le_div_iff₀ pos).mp step
  have u := mul_le_mul_of_nonneg_left v hU.le
  have w := mul_le_mul_of_nonneg_right ((le_max_right 2 (U*C)).trans hlog) (Nat.cast_nonneg (α:=ℝ) N)
  change U*z^d*(extrem k N:ℝ)≤N
  apply le_of_mul_le_mul_right (a:=z) _ zp
  rw [pow_succ] at u
  nlinarith only [u,w]

theorem manuscript_thin {k : ℕ} (hk : 2≤k) (input : QuantitativeDensityBound k) :
    LengthThin k := by
  intro d
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have U : 0<(Real.log 2)⁻¹^d := pow_pos (inv_pos.mpr hlog) _
  filter_upwards [real_log_saving hk input d U,eventually_ge_atTop 1] with N est hN
  have lg := (le_div_iff₀ hlog).mpr (floor_log_coeff (by omega : 0<N))
  have p := pow_le_pow_left₀ (Nat.cast_nonneg _) lg d
  rw [div_eq_mul_inv,mul_pow,mul_comm] at p
  exact_mod_cast (mul_le_mul_of_nonneg_right p (Nat.cast_nonneg (α:=ℝ) (extrem k N))).trans est

/-- The exact official little-o conclusion (for k for which an estimate is given). -/
theorem manuscript_lower {k : ℕ} (hk : 2≤k) (input : QuantitativeDensityBound k) :
    (fun N : ℕ => (extrem k N:ℝ)) =o[atTop] (fun N : ℕ => N/Real.log N) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro e he
  filter_upwards [real_log_saving hk input 1 (inv_pos.mpr he),eventually_ge_atTop 2] with N h hN
  have hp : 0<Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  simp only [pow_one] at h
  rw [Real.norm_natCast,Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le)]
  rw [←mul_div_assoc,le_div_iff₀ hp]
  have u := mul_le_mul_of_nonneg_left h he.le
  field_simp [he.ne'] at u
  nlinarith only [u]

end LTS142.PublishedDensity
