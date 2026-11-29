import AdjacentGapScales

namespace LTS142.Gap
open Finset Filter

noncomputable def adjacentExceptions (j p X : ℕ) := (range X).filter fun n =>
  (extrem j n-extrem (j-1) n)^p<n^(p-1) ∨ (extrem (j+1) n-extrem j n)^p<n^(p-1)

/-- A single set of upper natural density one supports both near-linear
gaps around the central extremum. Only that central density bound is needed. -/
theorem joint_upper_density {j : ℕ} (hj : 3≤j) (thin : LengthThin j) (p K H : ℕ) :
    ∃ X≥H, K*(adjacentExceptions j p X).card≤X := by
  classical
  obtain ⟨X,hx,G,pow,windows⟩ := shared_windows hj thin p (2*K) H
  have h0 := windows (j-1) (by omega) (by omega) (by omega) 0
  have h1 := windows j (by omega) (le_refl _) (by omega) 0
  have member {n k : ℕ} (hn : n∈range X) (fail : (extrem (k+1) n-extrem k n)^p<n^(p-1)) :
      n∈badAt k G 0 X := by
    apply mem_filter.mpr; refine ⟨hn,?_⟩
    simp only [Nat.zero_add]; by_contra! large
    have hd : G≤extrem (k+1) n-extrem k n := by omega
    exact (not_lt_of_ge (((Nat.pow_le_pow_left (mem_range.mp hn).le _).trans pow).trans
      (Nat.pow_le_pow_left hd _))) fail
  have sub : adjacentExceptions j p X⊆badAt (j-1) G 0 X∪badAt j G 0 X := by
    intro n hn; obtain ⟨hr,hw⟩ := mem_filter.mp hn
    rcases hw with first|last
    · exact mem_union_left _ (member hr (by rwa [show j-1+1=j by omega]))
    · exact mem_union_right _ (member hr last)
  have count := Nat.mul_le_mul_left (2*K) ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.mul_add] at count
  refine ⟨X,hx,?_⟩; nlinarith only [count,h0,h1]

end LTS142.Gap
