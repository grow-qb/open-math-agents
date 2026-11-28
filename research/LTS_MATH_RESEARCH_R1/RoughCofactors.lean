import Mathlib

/-! A lower-bound certificate for finite divisor covers with bounded cofactors. -/

namespace Erdos142RoughCofactors

/-- A large rough divisor is uniquely determined by its covering multiple
when every complementary factor is small and positive. -/
theorem collision {d e a b B : ℕ}
    (ha : 1 ≤ a) (haB : a ≤ B) (hb : 1 ≤ b) (hbB : b ≤ B)
    (hd : ∀ t, 1 ≤ t → t ≤ B → Nat.Coprime d t)
    (he : ∀ t, 1 ≤ t → t ≤ B → Nat.Coprime e t)
    (h : d*a=e*b) : d=e := by
  apply Nat.dvd_antisymm
  · apply (hd b hb hbB).dvd_of_dvd_mul_right
    exact ⟨a, h.symm⟩
  · apply (he a ha haB).dvd_of_dvd_mul_right
    exact ⟨b, h⟩

theorem card_le_of_cover (S V : Finset ℕ) (pick cof : ℕ → ℕ) (B : ℕ)
    (hrough : ∀ d ∈ S, ∀ t, 1 ≤ t → t ≤ B → Nat.Coprime d t)
    (hmem : ∀ d ∈ S, pick d ∈ V)
    (hfactor : ∀ d ∈ S, d * cof d = pick d)
    (hlo : ∀ d ∈ S, 1 ≤ cof d) (hhi : ∀ d ∈ S, cof d ≤ B) :
    S.card ≤ V.card := by
  have hinj : Set.InjOn pick (S : Set ℕ) := by
    intro d hd e he eq
    exact collision (hlo d hd) (hhi d hd) (hlo e he) (hhi e he)
      (hrough d hd) (hrough e he) ((hfactor d hd).trans (eq.trans (hfactor e he).symm))
  have hsub : S.image pick ⊆ V := by
    intro v hv
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
    exact hmem d hd
  simpa only [Finset.card_image_of_injOn hinj] using Finset.card_le_card hsub

end Erdos142RoughCofactors
