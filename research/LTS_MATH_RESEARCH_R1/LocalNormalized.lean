import LocalCyclic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sparse-or-deficit alternative in the paper's real normalization.
The cyclic numerator is an actual sum over all triples of residues. -/
namespace Erdos142LocalNat

noncomputable def density (m : ℕ) (A : ℕ → Bool) : ℝ :=
  (mass m A : ℝ) / (m : ℝ)^2

noncomputable def localCount (p m : ℕ) (A : ℕ → Bool) : ℝ :=
  (cyclicCount p m A : ℝ) / ((m : ℝ)^3 * (p : ℝ)^2)

theorem normalized_local_deficit {p m : ℕ} (hm : 0 < m) (hp : 4*m < p)
    (A : ℕ → Bool)
    (hdense : 64 ≤ density m A ^ 2 * m)
    (hsparse : (offCount m A : ℝ) ≤ density m A ^ 3 * m^2 / 64) :
    localCount p m A + density m A^3 * m^2 / (32 * p^2) ≤
      density m A^3 * localCount p m (fun _ => true) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hd : (64 : ℝ)*(m:ℝ)^3 ≤ (mass m A : ℝ)^2 := by
    unfold density at hdense
    field_simp at hdense
    nlinarith only [hdense, hm']
  have hs : (64 : ℝ)*(m:ℝ)^4 * offCount m A ≤ (mass m A : ℝ)^3 := by
    unfold density at hsparse
    field_simp at hsparse
    nlinarith only [hsparse, hm', sq_pos_of_pos hm']
  have hn := cyclic_local_deficit hp A (by exact_mod_cast hd) (by exact_mod_cast hs)
  have hr : (mass m A : ℝ)^3 * (m:ℝ)^5 +
      32*(m:ℝ)^6 * cyclicCount p m A ≤
      32*(mass m A : ℝ)^3 * cyclicCount p m (fun _ => true) := by exact_mod_cast hn
  unfold localCount density
  field_simp
  nlinarith only [hr, hm', hp']

/-- Every sufficiently dense local window is rich in nonzero frames or has a
normalized weighted counting deficit. Equality at the sparse cutoff is allowed. -/
theorem normalized_local_alternative {p m : ℕ} (hm : 0 < m) (hp : 4*m < p)
    (A : ℕ → Bool) (hdense : 64 ≤ density m A ^ 2 * m) :
    density m A ^ 3 * m^2 / 64 ≤ (offCount m A : ℝ) ∨
    localCount p m A + density m A ^ 3 * m^2 / (32 * p^2) ≤
      density m A ^ 3 * localCount p m (fun _ => true) := by
  by_cases h : density m A ^ 3 * m^2 / 64 ≤ (offCount m A : ℝ)
  · exact Or.inl h
  · exact Or.inr (normalized_local_deficit hm hp A hdense (le_of_not_ge h))

end Erdos142LocalNat
