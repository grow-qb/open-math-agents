import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Erdos142Direct
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def ind (S : Finset ι) (i : ι) : ℝ := if i∈S then 1 else 0

omit [Fintype ι] in
theorem ind_nonneg (S : Finset ι) (i : ι) : 0 ≤ ind S i := by
  unfold ind; split <;> norm_num

theorem sum_ind (S : Finset ι) : ∑ i, ind S i = (S.card:ℝ) := by
  simp [ind, sum_ite_mem]

theorem balanced_masses (A I : Finset ι) (hAI : A ⊆ I) (α : ℝ)
    (ha : 0 ≤ α) (hu : α ≤ 1) (hd : (I.card:ℝ)*α=A.card) :
    (∑ i, |ind A i-α*ind I i|) = 2*(1-α)*A.card ∧
    (∑ i, (ind A i-α*ind I i)^2) = (1-α)*A.card := by
  have h₁ (i) : |ind A i-α*ind I i| = (1-2*α)*ind A i + α*ind I i := by
    by_cases hi : i∈A
    · have hi' := hAI hi
      simp only [ind, if_pos hi, if_pos hi', mul_one, abs_of_nonneg (sub_nonneg.mpr hu)]
      ring
    · by_cases h : i∈I <;> simp [ind, hi, h, abs_of_nonneg ha]
  have h₂ (i) : (ind A i-α*ind I i)^2 = (1-2*α)*ind A i + α^2*ind I i := by
    by_cases hi : i∈A
    · have hi' := hAI hi
      simp only [ind, if_pos hi, if_pos hi', mul_one]; ring
    · by_cases h : i∈I <;> simp [ind, hi, h]
  constructor
  · simp only [h₁, sum_add_distrib, ← mul_sum, sum_ind]
    linarith
  · simp only [h₂, sum_add_distrib, ← mul_sum, sum_ind]
    nlinarith only [hd, congrArg (fun x:ℝ => α*x) hd]

theorem indicator_energy (A : Finset ι) :
    (∑ x, (ind A x)^2) = (A.card:ℝ) := by
  simpa [ind, apply_ite (fun z:ℝ => z^2)] using sum_ind A

end Erdos142Direct
