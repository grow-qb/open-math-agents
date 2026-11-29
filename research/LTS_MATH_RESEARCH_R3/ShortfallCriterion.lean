import RareScaleComparison
import SourceCompatibility
namespace LTS142.Charts
open Filter Finset Asymptotics LTS142.Gap LTS142.ScaleLoss

theorem dominated_iff {f g : ℕ → ℝ} (hf : ∀ m,0≤f m) (hg : ∀ m,0≤g m) :
    dominated f g ↔ f=o[atTop]g := by
  rw [isLittleO_iff_nat_mul_le]
  simp only [dominated,Real.norm_eq_abs,abs_of_nonneg (hf _),abs_of_nonneg (hg _)]

theorem nonnegative_large {k : ℕ} (hk : 2≤k) (m : ℕ) (T : ℝ) : 0≤largeDeficits k m T := by
  unfold largeDeficits; apply add_nonneg (by norm_num); apply sum_nonneg
  intro j _; split <;> first | exact deficit_nonneg hk j | exact le_refl _

theorem cumulative_historical :
    ((fun N : ℕ => (extrem 3 N:ℝ)) =o[atTop] (fun N : ℕ => (extrem 4 N:ℝ))) ↔
    cumulative 4=o[atTop]cumulative 3 := by
  have nonneg {k : ℕ} (hk : 2≤k) (m : ℕ) : 0≤cumulative k m :=
    (div_nonneg (by positivity) (extrem_pos hk m).le).trans (cumulative_bounds hk m).1
  have comp {k : ℕ} (hk : 2≤k) : ∀ᶠ m : ℕ in atTop, inverseAt k m≤2*cumulative k m ∧ cumulative k m≤2*inverseAt k m := by
    apply Filter.Eventually.of_forall; intro m; obtain ⟨A,B⟩:=cumulative_bounds hk m
    exact ⟨by linarith only [A,nonneg hk m],B⟩
  exact ratio_iff_littleO.symm.trans (dyadic_historical.trans ((comparison_transfer (comp (by decide)) (comp (by decide))).trans
    (dominated_iff (nonneg (by decide)) (nonneg (by decide)))))

theorem source_thresholded_historical (source : OAI.Erdos3.QuantitativeDensityTheorem) (b : ℕ) :
    ((fun N : ℕ => (extrem 3 N:ℝ)) =o[atTop] (fun N : ℕ => (extrem 4 N:ℝ))) ↔
    (fun m : ℕ => largeDeficits 4 m ((m:ℝ)^b))=o[atTop](fun m : ℕ => largeDeficits 3 m ((m:ℝ)^b)) := by
  have h3:=LTS142.PublishedDensity.manuscript_thin (by decide : 2≤3) (source 3 (by decide))
  have h4:=LTS142.PublishedDensity.manuscript_thin (by decide : 2≤4) (source 4 (by decide))
  exact (rare_scale_iff h3 h4 b).trans (dominated_iff (fun m => nonnegative_large (by decide) m _) (fun m => nonnegative_large (by decide) m _))
end LTS142.Charts
