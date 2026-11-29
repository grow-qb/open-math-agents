import FourChartEquivalence

namespace LTS142.ChartSource
open Finset LTS142.Charts
noncomputable abbrev r (k N : ℕ) := Set.IsAPOfLengthFree.maxCard k N

def H1 : Prop :=
  ∃ p K : ℕ, 2 ≤ p ∧ ∀ (M : ℕ) (B : Fin 4 → Finset ℕ), 0 < M →
    (∀ j, B j ⊆ range M ∧ (p - 1) * r 4 M ≤ p * (B j).card ∧
      ∀ u d, 0 < d → ¬ ∀ k < 4, u + k * d ∈ B j) →
    (∀ (j : Fin 4 → Fin 4) (u : Fin 4 → ℕ), j 0 ≠ j 1 →
      (∀ k, u k ∈ B (j k)) →
      ((j 0).val + 4 * u 0) + ((j 2).val + 4 * u 2) = 2 * ((j 1).val + 4 * u 1) →
      ((j 1).val + 4 * u 1) + ((j 3).val + 4 * u 3) = 2 * ((j 2).val + 4 * u 2) → False) →
    4 * M ≤ (∑ j, (B j).card) ^ 2 →
    (∑ j, (B j).card) ^ 3 ≤ K * (4 * M) * (r 3 (4 * M)) ^ 2


theorem exact_chart_type : H1=FourChartHyp := rfl

theorem exact_global_equivalence : H1 ↔ GlobalComparison := four_chart_iff_global
end LTS142.ChartSource
