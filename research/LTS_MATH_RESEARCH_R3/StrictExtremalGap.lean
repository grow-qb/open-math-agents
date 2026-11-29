import BoundaryMaximality

namespace LTS142.Gap
open Finset LTS142.Boundary

/-- Every three-free subset of [1,N], N≥54, admits an inclusion
extension at a point at most 54. The remaining old points can be
arbitrarily far to the right. -/
theorem boundary_augmentation {N : ℕ} (_hn : 54≤N) (S : Finset ℕ) (hs : S⊆Icc 1 N)
    (hf : (S:Set ℕ).IsAPOfLengthFree (3:ℕ)) :
    ∃ y∈Icc 1 54, y∉S ∧ (↑(insert y S):Set ℕ).IsAPOfLengthFree (4:ℕ) := by
  obtain ⟨x,hx,ho⟩ := boundary_open (shift_no_three hf)
  exact ⟨x+1,mem_Icc.mpr ⟨by omega,by omega⟩,fun h => ho (Or.inl h),visible_insert hs hf ho⟩

theorem strict_extremal_gap {N : ℕ} (hn : 54≤N) : extrem 3 N<extrem 4 N := by
  obtain ⟨S,hs,hf,he,_⟩ := Erdos142Ambient.official_extremizer (N:=N) (by omega) (show 0<2 by decide)
  obtain ⟨y,hy,hy',hnew⟩ := boundary_augmentation hn S hs hf
  have hsub : insert y S⊆Icc 1 N := insert_subset (mem_Icc.mpr
    ⟨(mem_Icc.mp hy).1,by have := (mem_Icc.mp hy).2; omega⟩) hs
  have h := LTS142.Rulers.four_cap hsub hnew
  rw [card_insert_of_notMem hy',he] at h
  exact h

end LTS142.Gap
