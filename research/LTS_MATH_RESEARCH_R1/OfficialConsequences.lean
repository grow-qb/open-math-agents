import OfficialRoth
import PaletteBudget

/-! Applications to the actual extremal cardinalities in the pinned
Erdős #142 formulation. -/
namespace Erdos142Ambient
open Finset Erdos142Window Real

theorem official_half_max_spectrum {S : Finset ℕ} {N D : ℕ} (hS : S⊆Icc 1 N)
    (hfree : (S:Set ℕ).IsAPOfLengthFree 3) (hn : 0<N) (hlog : 256≤log (N:ℝ))
    (hD : 2≤D) (hcut : (D:ℝ)≤log (N:ℝ)/100)
    (hhalf : Set.IsAPOfLengthFree.maxCard 3 N≤2*S.card) :
    ∀ p (hp : p.Prime), 2*N<p → p<4*N →
      witness S N D p hp (density S N) ((density S N)^2/(10^14*(loss D:ℝ))) :=
  half_max_spectrum hS ((official_three_free S).mp hfree) hn hlog hD hcut (by rwa [← official_r3_eq])

theorem official_max_spectrum {S : Finset ℕ} {N D : ℕ} (hS : S⊆Icc 1 N)
    (hfree : (S:Set ℕ).IsAPOfLengthFree 3) (hlog : 256≤log (N:ℝ))
    (hD : 2≤D) (hcut : (D:ℝ)≤log (N:ℝ)/100)
    (hmax : S.card=Set.IsAPOfLengthFree.maxCard 3 N) :
    ∀ p (hp : p.Prime), 2*N<p → p<4*N →
      witness S N D p hp (density S N) ((density S N)^2/(10^14*(loss D:ℝ))) := by
  have hn : 0<N := by
    by_contra! h
    have hz : N=0 := by omega
    simp [hz] at hlog
    linarith
  exact official_half_max_spectrum hS hfree hn hlog hD hcut (by omega)

/-- A necessary condition on every maximizer at every length violating
r₄(N)^3 ≤ N r₃(N)^2. This is a finite conditional, with no existence
claim for lengths at which the comparison fails. -/
theorem official_grid_obstruction {S : Finset ℕ} {N Q B : ℕ} (hS : S⊆Icc 1 N)
    (hmax : S.card=Set.IsAPOfLengthFree.maxCard 4 N) (hQ : 0<Q) (hB : 0<B)
    (budget : (8*(Q*B))^2*S.card≤N*(Set.IsAPOfLengthFree.maxCard 3 (Q*B))^2)
    (bad : N*(Set.IsAPOfLengthFree.maxCard 3 N)^2 < (Set.IsAPOfLengthFree.maxCard 4 N)^3) :
    ∃ P⊆positiveFibers S Q (N/(B*Q)), packing Q P ∧ S.card<6*P.card := by
  rw [official_r3_eq] at budget bad
  apply restricted_linear_matching hS hQ hB budget
  rwa [hmax]

/-- An exact extraction criterion for the relative comparison. Only
arithmetic divisibility and an integer cutoff are used to restrict edges. -/
theorem comparison_of_small_packing {S : Finset ℕ} {N Q B : ℕ} (hS : S⊆Icc 1 N)
    (hmax : S.card=Set.IsAPOfLengthFree.maxCard 4 N) (hQ : 0<Q) (hB : 0<B)
    (budget : (8*(Q*B))^2*S.card≤N*(Set.IsAPOfLengthFree.maxCard 3 (Q*B))^2)
    (small : ∀ P⊆positiveFibers S Q (N/(B*Q)), packing Q P → 6*P.card≤S.card) :
    (Set.IsAPOfLengthFree.maxCard 4 N)^3 ≤ N*(Set.IsAPOfLengthFree.maxCard 3 N)^2 := by
  by_contra! h
  obtain ⟨P,hP,hd,hlarge⟩ := official_grid_obstruction hS hmax hQ hB budget h
  exact hlarge.not_ge (small P hP hd)

end Erdos142Ambient
