import PublishedComparisons

namespace OAI

namespace Erdos3

def HasAP (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

def APFree (A : Set ℕ) (k : ℕ) : Prop := ¬ HasAP A k

noncomputable def extremalNumber (k N : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc 1 N).powerset).filter fun S : Finset ℕ ↦ APFree (S : Set ℕ) k).sup
    Finset.card

end Erdos3

open scoped BigOperators

namespace Erdos3

noncomputable def reciprocalTerm (A : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact if n ∈ A then (n : ℝ)⁻¹ else 0

end Erdos3

namespace Erdos3

def QuantitativeDensityBound (k : ℕ) : Prop :=
  ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
    ∀ N : ℕ, 3 ≤ N →
      (extremalNumber k N : ℝ) ≤
        C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))

def QuantitativeDensityTheorem : Prop :=
  ∀ k : ℕ, 3 ≤ k → QuantitativeDensityBound k

def ReciprocalProgressionTheorem : Prop :=
  ∀ A : Set ℕ, ¬ Summable (reciprocalTerm A) → ∀ k : ℕ, HasAP A k

end Erdos3

end OAI

namespace LTS142.SourceCompatibility
open Filter

theorem models_match (k N : ℕ) :
    OAI.Erdos3.extremalNumber k N = LTS142.PublishedDensity.extremalNumber k N := rfl

theorem statements_match (k : ℕ) :
    OAI.Erdos3.QuantitativeDensityBound k ↔ LTS142.PublishedDensity.QuantitativeDensityBound k := Iff.rfl

theorem source_to_lower (source : OAI.Erdos3.QuantitativeDensityTheorem)
    (k : ℕ) (hk : 1<k) :
    (fun N : ℕ => (Set.IsAPOfLengthFree.maxCard k N:ℝ)) =o[atTop] (fun N : ℕ => N/Real.log N) :=
  LTS142.PublishedDensity.all_lower source k hk

theorem source_to_joint (source : OAI.Erdos3.QuantitativeDensityTheorem)
    (j : ℕ) (hj : 3≤j) (p K H : ℕ) :
    ∃ X≥H, K*(LTS142.Gap.adjacentExceptions j p X).card≤X :=
  LTS142.PublishedDensity.adjacent_from_manuscript source j hj p K H

end LTS142.SourceCompatibility
