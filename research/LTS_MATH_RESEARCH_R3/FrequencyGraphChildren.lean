import OfficialFrequencyGraph
import CyclicPublishedDensity
import SourceCompatibility
namespace LTS142.GraphChildSource
open Filter Real LTS142.FrequencyGraph LTS142.PublishedDensity

def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (η : ℝ) (ξ : ZMod p → ZMod p),
    (∀ x, |f x| ≤ 1) → 0 ≤ η →
    (p : ℝ) ^ 3 * η ≤
      ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 →
    (p : ℝ) ^ 3 * η ^ 4 ≤
      (((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
          ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℝ)

def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    ∀ E : Finset (ZMod p),
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
      (∃ ξ : ZMod p → ZMod p,
        (p : ℝ) ^ 3 * (α ^ 4 / 6) ^ 8 ≤
          ∑ h : ZMod p,
            ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 ∧
        (p : ℝ) ^ 3 * (α ^ 4 / 6) ^ 32 ≤
          (((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
              ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℝ)) →
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5

theorem energy_child : H1 := by
  intro p hp f η ξ bounded pos mass
  have result := derivative_graph_energy (Erdos142Fourier.standardCharacter p) f η ξ bounded pos mass
  rw [same_ordered_count] at result; exact result

theorem density_child (source : OAI.Erdos3.QuantitativeDensityTheorem) : H2 := by
  refine ⟨1,by norm_num,?_⟩
  filter_upwards [real_log_saving (by decide : 2≤4) (source 4 (by decide)) 5 (U:=1) (by norm_num),eventually_ge_atTop 2] with p bound hp
  intro _ E; dsimp only; intro free _
  have cap := cyclic_cap (by decide : 2≤4) (E:=E) free
  rw [same_extremum (by decide) (by omega)] at cap
  have upper : (E.card:ℝ)≤LTS142.Gap.extrem 4 p := by exact_mod_cast cap
  have positive : 0<Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast (show 1<p by omega))
  have h := (mul_le_mul_of_nonneg_left upper (pow_nonneg positive.le 5)).trans (by simpa using bound)
  apply (le_div_iff₀ (pow_pos positive 5)).mpr; nlinarith only [h]
end LTS142.GraphChildSource
