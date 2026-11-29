import ManuscriptTransfer
import JointGapDensity

namespace LTS142.PublishedDensity
open Finset Filter LTS142.Gap

theorem two_extremum {N : ℕ} (hn : 0<N) : extrem 2 N=1 := by
  obtain ⟨A,hA,hf,hc,_⟩ := Erdos142Ambient.official_extremizer hn (show 0<1 by decide)
  change A.card=extrem 2 N at hc
  have pos := (LTS142.Rulers.extremal_range hn (by decide : 2≤2)).1
  have cap : A.card≤1 := by
    by_contra! bad
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp bad
    have prohib {x y : ℕ} (xA : x∈A) (yA : y∈A) (xy : x<y) : False := by
      apply (Erdos142Ambient.official_free_iff A 2 (by decide)).mp hf x (y-x) (by omega)
      intro i hi; interval_cases i
      · simpa using xA
      · simpa [Nat.add_sub_of_le xy.le] using (show x+(y-x)∈A by rwa [show x+(y-x)=y by omega])
    rcases lt_or_gt_of_ne ne with h|h
    · exact prohib ha hb h
    · exact prohib hb ha h
  change 0<extrem 2 N at pos
  omega

theorem two_lower : (fun N : ℕ => (extrem 2 N:ℝ)) =o[atTop] (fun N : ℕ => N/Real.log N) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro e he
  have h := (Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [Asymptotics.isLittleO_iff.mp h he,eventually_ge_atTop 2] with N est hn
  have hp : 0<Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  simp only [Function.comp_apply,id_eq,Real.norm_of_nonneg hp.le,Real.norm_natCast] at est
  rw [two_extremum (by omega),Nat.cast_one,norm_one,
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le),←mul_div_assoc,le_div_iff₀ hp,one_mul]
  exact est

/-- All quantifiers from the official lower variant, including k=2 which
is outside the external source theorem's range. -/
theorem all_lower (source : ∀ k : ℕ, 3≤k → QuantitativeDensityBound k)
    (k : ℕ) (hk : 1<k) :
    (fun N : ℕ => (extrem k N:ℝ)) =o[atTop] (fun N : ℕ => N/Real.log N) := by
  rcases eq_or_ne k 2 with rfl|ne
  · exact two_lower
  · exact manuscript_lower (by omega) (source k (by omega))

theorem adjacent_from_manuscript (source : ∀ k : ℕ, 3≤k → QuantitativeDensityBound k)
    (j : ℕ) (hj : 3≤j) (p K H : ℕ) :
    ∃ X≥H, K*(adjacentExceptions j p X).card≤X :=
  joint_upper_density hj (manuscript_thin (by omega) (source j hj)) p K H

end LTS142.PublishedDensity
