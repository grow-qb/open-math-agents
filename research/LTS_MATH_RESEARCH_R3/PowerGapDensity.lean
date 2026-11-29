import NearLinearGap

namespace LTS142.Gap
open Finset Filter

noncomputable def powerExceptions (p X : ℕ) := (range X).filter fun n =>
  (extrem 4 n-extrem 3 n)^p<n^(p-1)

/-- For every positive integer p the lengths with gap at least
n^(1-1/p) have upper natural density one. The integer statement avoids
rounding real powers and includes an arbitrarily small error proportion. -/
theorem near_linear_upper_density (thin : RothThin) (p K H : ℕ) :
    ∃ X≥H, K*(powerExceptions p X).card≤X := by
  obtain ⟨X,hx,G,hm,hw⟩ := near_linear_windows thin p K H
  refine ⟨X,hx,le_trans (Nat.mul_le_mul_left _ (card_le_card (t:=badWindow G 0 X) ?_)) (hw 0)⟩
  intro n hn
  obtain ⟨hr,he⟩ := mem_filter.mp hn
  apply mem_filter.mpr; refine ⟨hr,?_⟩
  simp only [Nat.zero_add]
  by_contra! hbad
  have add : G≤extrem 4 n-extrem 3 n := by omega
  have go := (((Nat.pow_le_pow_left (mem_range.mp hr).le (p-1)).trans hm).trans (Nat.pow_le_pow_left add p))
  exact (not_lt_of_ge go) he

/-- No fixed power below one bounds the additive gap at every large n. -/
theorem near_linear_often (thin : RothThin) (p H : ℕ) :
    ∃ n≥H, n^(p-1)≤(extrem 4 n-extrem 3 n)^p := by
  obtain ⟨X,hx,he⟩ := near_linear_upper_density thin p 2 (2*H+2)
  by_contra! never
  have sub : Ico H X⊆powerExceptions p X := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr hu,never n hl⟩
  have sz := card_le_card sub
  rw [Nat.card_Ico] at sz; omega

end LTS142.Gap
