import DensityScaleSpikes
import HistoricalLittleO
namespace LTS142.Charts
open Finset Filter LTS142.Gap LTS142.ScaleLoss LTS142.Rulers

noncomputable def cumulative (k m : ℕ) := 1+∑ j∈range m, shortfall k j
noncomputable def largeDeficits (k m : ℕ) (threshold : ℝ) :=
  1+∑ j∈range m, if threshold<shortfall k j then shortfall k j else 0

theorem inverse_one {k : ℕ} (hk : 2≤k) : inverseAt k 0=1 := by
  have bounds:=extremal_range (N:=1) (by decide) hk
  change 0<extrem k 1 ∧ extrem k 1≤1 at bounds
  have eq : extrem k 1=1 := by omega
  simp [inverseAt,eq]

theorem cumulative_bounds {k : ℕ} (hk : 2≤k) (m : ℕ) :
    inverseAt k m≤cumulative k m ∧ cumulative k m≤2*inverseAt k m := by
  induction m with
  | zero => simp [cumulative,inverse_one hk]
  | succ m ih =>
    have st:=inverse_step hk m
    simp only [cumulative,sum_range_succ] at ih ⊢
    constructor <;> linarith only [ih.1,ih.2,st.1,st.2]

theorem deficit_nonneg {k : ℕ} (hk : 2≤k) (j : ℕ) : 0≤shortfall k j := by
  have st:=inverse_step hk j
  linarith only [st.1,st.2]

theorem discard_small {k m : ℕ} (hk : 2≤k) {T : ℝ} (hT : 0≤T) :
    largeDeficits k m T≤cumulative k m ∧ cumulative k m≤largeDeficits k m T+m*T := by
  let f := shortfall k
  have le (j : ℕ) : (if T<f j then f j else 0)≤f j := by split <;> simp_all [f,deficit_nonneg hk]
  have cap (j : ℕ) : f j≤(if T<f j then f j else 0)+T := by split <;> simp_all
  have lo:=sum_le_sum (s:=range m) (fun j _ => le j)
  have hi:=sum_le_sum (s:=range m) (fun j _ => cap j)
  rw [sum_add_distrib] at hi
  simp only [sum_const,card_range,nsmul_eq_mul] at hi
  unfold cumulative largeDeficits
  change (∑ j∈range m, (if T<shortfall k j then shortfall k j else 0))≤_ at lo
  dsimp only [f] at hi; constructor <;> linarith only [lo,hi]

theorem thin_power_inverse {k : ℕ} (hk : 2≤k) (thin : LengthThin k) (b : ℕ) :
    ∀ᶠ m : ℕ in atTop, (m:ℝ)^b≤ inverseAt k m := by
  obtain ⟨K,hK⟩:=eventually_atTop.mp (thin b)
  filter_upwards [eventually_ge_atTop K] with m hm
  have ld := hK (2^m) (hm.trans (show m≤2^m from Nat.lt_two_pow_self.le))
  rw [Nat.log_pow (by decide : 1<2)] at ld
  unfold inverseAt; apply (le_div_iff₀ (extrem_pos hk m)).mpr; exact_mod_cast ld

theorem rare_deficits_capture {k : ℕ} (hk : 2≤k) (thin : LengthThin k) (b : ℕ) :
    ∀ᶠ m : ℕ in atTop, inverseAt k m≤2*largeDeficits k m ((m:ℝ)^b) ∧
      largeDeficits k m ((m:ℝ)^b)≤2*inverseAt k m := by
  filter_upwards [thin_power_inverse hk thin (b+2),eventually_ge_atTop 2] with m grow hm
  have high:=cumulative_bounds hk m
  have clip:=discard_small (k:=k) (m:=m) hk (pow_nonneg (Nat.cast_nonneg (α:=ℝ) m) b)
  have two : (2:ℝ)≤m := by exact_mod_cast hm
  have room := mul_le_mul_of_nonneg_right two (show 0≤(m:ℝ)*(m:ℝ)^b by positivity)
  rw [pow_add,pow_two] at grow
  constructor <;> nlinarith only [room,grow,high.1,high.2,clip.1,clip.2]
end LTS142.Charts
