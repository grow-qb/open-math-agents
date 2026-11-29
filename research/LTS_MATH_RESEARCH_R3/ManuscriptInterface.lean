import GeneralDensityDrops
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace LTS142.PublishedDensity
open Finset Filter LTS142.Gap

/-- Literal arithmetic-progression predicate used in the OpenAI manuscript Model.lean. -/
def HasAP (A : Set ℕ) (k : ℕ) : Prop := ∃ a d : ℕ, 0<d ∧ ∀ i<k, a+i*d∈A

def APFree (A : Set ℕ) (k : ℕ) : Prop := ¬ HasAP A k

noncomputable def extremalNumber (k N : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc 1 N).powerset).filter fun S : Finset ℕ ↦ APFree (S:Set ℕ) k).sup Finset.card

def QuantitativeDensityBound (k : ℕ) : Prop :=
  ∃ C c η : ℝ, 0<C ∧ 0<c ∧ 0<η ∧ ∀ N : ℕ, 3≤N →
    (extremalNumber k N:ℝ)≤C*N*Real.exp (-c*(Real.log (Real.log N))^(1+η))

theorem same_predicate (A : Finset ℕ) {k : ℕ} (hk : 2≤k) :
    APFree (A:Set ℕ) k ↔ (A:Set ℕ).IsAPOfLengthFree k := by
  rw [Erdos142Ambient.official_free_iff _ _ hk]; unfold APFree HasAP
  push Not; rfl

theorem same_extremum {k N : ℕ} (hk : 2≤k) (hn : 0<N) :
    extremalNumber k N=extrem k N := by
  classical
  obtain ⟨F,hF,hf,he,_⟩ := Erdos142Ambient.official_extremizer hn (show 0<k-1 by omega)
  rw [show k-1+1=k by omega] at hf he
  unfold extremalNumber
  apply le_antisymm
  · apply Finset.sup_le; intro S h
    obtain ⟨hs,hfree⟩ := mem_filter.mp h
    exact LTS142.Rulers.length_cap (mem_powerset.mp hs) ((same_predicate _ hk).mp hfree)
  · change F.card=extrem k N at he
    rw [←he]; apply Finset.le_sup (f:=card)
    exact mem_filter.mpr ⟨mem_powerset.mpr hF,(same_predicate _ hk).mpr hf⟩

/-- Integer base-two logarithm compared directly with the real natural logarithm. -/
theorem floor_log_coeff {N : ℕ} (hn : 0<N) :
    (Nat.log 2 N:ℝ)*Real.log 2≤Real.log N := by
  have z : (2:ℝ)^(Nat.log 2 N)≤N := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) z

theorem eventual_loglog_power {η : ℝ} (he : 0<η) (H : ℝ) :
    ∀ᶠ N : ℕ in atTop, H≤(Real.log (Real.log N))^η := by
  have grow := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  let T := Real.exp (Real.log (max 1 H)/η)
  filter_upwards [grow.eventually_ge_atTop T] with N hN
  change T≤Real.log (Real.log N) at hN
  have ypos := (Real.exp_pos _).trans_le hN
  have logs := Real.log_le_log (Real.exp_pos _) hN
  rw [Real.log_exp] at logs
  have up := (div_le_iff₀ he).mp logs
  have z := Real.exp_le_exp.mpr up
  rw [Real.exp_log (by positivity : 0<max 1 H)] at z
  rw [Real.rpow_def_of_pos ypos]
  exact (le_max_right 1 H).trans z

end LTS142.PublishedDensity
