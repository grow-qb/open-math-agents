import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import DisjointSteps

namespace Erdos142Ambient
open Finset

/-- The exact predicate used by the pinned Formal Conjectures entry, for
finite positive-step progressions of length at least two in the naturals. -/
theorem official_free_iff (S : Set ℕ) (k : ℕ) (hk : 2≤k) :
    S.IsAPOfLengthFree k ↔ ∀ x d : ℕ, 0<d → ¬ (∀ i<k, x+i*d∈S) := by
  constructor
  · intro hf x d hd hall
    let P := (range k).image (fun i : ℕ => x+i*d)
    have hinj : Function.Injective (fun i : ℕ => x+i*d) := by
      intro i j hij
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hcard : P.card=k := by dsimp [P]; rw [card_image_of_injective _ hinj,card_range]
    have hp : (P:Set ℕ)⊆S := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact hall i (mem_range.mp hi)
    have hAP : (P:Set ℕ).IsAPOfLength k := by
      refine ⟨x,d,?_,?_⟩
      · simp [hcard]
      · ext y
        simp [P]
    have he := hf P hp hAP
    have hh : k≤1 := by exact_mod_cast he
    omega
  · intro h t hts ht
    obtain ⟨x,d,hcard,he⟩ := ht
    have hmem (i) (hi : i<k) : x+i*d ∈t := by
      rw [he]
      exact ⟨i,by exact_mod_cast hi,by simp⟩
    by_cases hd : 0<d
    · exact False.elim (h x d hd fun i hi => hts (hmem i hi))
    · have hd₀ : d=0 := by omega
      have hsub : t⊆{x} := by
        rw [he]; rintro y ⟨i,_,rfl⟩
        simp [hd₀]
      have hc := Set.encard_le_encard hsub
      rw [← hcard,ENat.card_coe_set_eq]
      simpa using hc

theorem official_four_free (S : Finset ℕ) :
    (S:Set ℕ).IsAPOfLengthFree 4 ↔ FourFree S := by
  rw [show (4:ℕ∞)=(4:ℕ) by rfl,official_free_iff _ 4 (by decide)]
  constructor
  · intro h x d hd h₀ h₁ h₂ h₃
    apply h x d hd
    intro i hi
    interval_cases i <;> simp_all
  · intro h x d hd hall
    apply h x d hd (by simpa using hall 0 (by decide)) (by simpa using hall 1 (by decide)) (hall 2 (by decide))
    exact hall 3 (by decide)

end Erdos142Ambient
