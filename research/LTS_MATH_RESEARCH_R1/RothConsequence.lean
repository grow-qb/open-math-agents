import PhaseFormula
import Mathlib.Combinatorics.Additive.AP.Three.Defs

namespace Erdos142Ambient
open Finset Erdos142Window

theorem no_short_triples {S : Finset ℕ} (hfree : ThreeAPFree (S:Set ℕ)) (Q B N : ℕ) :
    shortPairs S Q B N=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨ht,hne,_,_,c,hc,hmid⟩ := mem_filter.mp hz
  obtain ⟨ha,hb⟩ := mem_product.mp ht
  exact hne (hfree ha hb hc (by omega))

theorem density_pos_of_size {S : Finset ℕ} {D N : ℕ}
    (hD : 2≤D) (hsize : 10^13*(loss D:ℝ) ≤ (density S N)^2*N) : 0<density S N ∧ 0<N := by
  have hL : 0<(loss D:ℝ) := by exact_mod_cast Nat.mul_pos (stride_pos D) (pow_pos (by omega : 0<D) 9)
  have hh : 0<(density S N)^2*N := (show 0<10^13*(loss D:ℝ) by positivity).trans_le hsize
  have ha : 0≤density S N := by unfold density; positivity
  constructor
  · rcases ha.eq_or_lt with he|he
    · simp [← he] at hh
    · exact he
  · by_contra! he
    have hz : N=0 := by omega
    simp [hz] at hh

/-- Every progressions-free set above the explicit size threshold has
a large coefficient outside all prescribed arcs at each ambient prime. -/
theorem three_free_spectrum {S : Finset ℕ} {D N : ℕ} (hS : S⊆Icc 1 N)
    (hfree : ThreeAPFree (S:Set ℕ)) (hD : 2≤D)
    (hsize : 10^13*(loss D:ℝ) ≤ (density S N)^2*N) :
    ∀ p (hp : p.Prime), 2*N<p → p<4*N →
      witness S N D p hp (density S N) ((density S N)^2/(10^14*(loss D:ℝ))) := by
  rcases quantitative_alternative S N D hS hD hsize with h|h
  · rw [no_short_triples hfree,card_empty,Nat.cast_zero] at h
    have ⟨ha,hN⟩ := density_pos_of_size hD hsize
    have hL : 0<(loss D:ℝ) := by exact_mod_cast Nat.mul_pos (stride_pos D) (pow_pos (by omega : 0<D) 9)
    exact False.elim ((show 0<(density S N)^3*N^2/(10^12*(loss D:ℝ)) by positivity).not_ge h)
  · exact h

theorem interval_extremizer (N : ℕ) :
    ∃ S⊆Icc 1 N, S.card=rothNumberNat N ∧ ThreeAPFree (S:Set ℕ) := by
  obtain ⟨S,hS,hc,hf⟩ := addRothNumber_spec (Icc 1 N)
  refine ⟨S,hS,hc.trans ?_,hf⟩
  have he : Icc 1 N=Ico 1 (N+1) := by ext n; simp
  rw [he,addRothNumber_Ico]
  simp

end Erdos142Ambient
