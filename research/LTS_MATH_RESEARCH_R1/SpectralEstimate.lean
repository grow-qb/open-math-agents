import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! The finite L-infinity/L²/L² estimate after a modulation in the 3AP step. -/
namespace Erdos142Fourier
open Finset

theorem pair_energy {ι : Type*} [Fintype ι] (y z : ι → ℝ)
    {b c δ : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hy : ∑ i, (y i)^2 ≤ b^2*δ) (hz : ∑ i, (z i)^2 ≤ c^2*δ) :
    ∑ i, y i*z i ≤ b*c*δ := by
  have h := sum_nonneg (s := (univ : Finset ι)) (fun i _ => sq_nonneg (c*y i-b*z i))
  have hpoly (i : ι) : (c*y i-b*z i)^2 =
      c^2*(y i)^2 - (2*b*c)*(y i*z i) + b^2*(z i)^2 := by ring
  simp only [hpoly, sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
  have h₁ := mul_le_mul_of_nonneg_left hy (sq_nonneg c)
  have h₂ := mul_le_mul_of_nonneg_left hz (sq_nonneg b)
  apply le_of_mul_le_mul_left (a := 2*b*c) _ (by positivity)
  nlinarith only [h, h₁, h₂]

theorem modulated_sup_bound {ι : Type*} [Fintype ι] (a b c : Equiv.Perm ι)
    (X Y Z : ι → ℝ) {s B C δ : ℝ}
    (hB : 0 < B) (hC : 0 < C) (hs : 0 ≤ s)
    (hX : ∀ i, X i ≤ s) (hY : ∀ i, 0 ≤ Y i) (hZ : ∀ i, 0 ≤ Z i)
    (hYY : ∑ i, (Y i)^2 ≤ B^2*δ) (hZZ : ∑ i, (Z i)^2 ≤ C^2*δ) :
    ∑ i, X (a i) * Y (b i) * Z (c i) ≤ s*B*C*δ := by
  have h₁ : ∑ i, (Y (b i))^2 ≤ B^2*δ := by
    simpa only [Equiv.sum_comp b (fun i => (Y i)^2)] using hYY
  have h₂ : ∑ i, (Z (c i))^2 ≤ C^2*δ := by
    simpa only [Equiv.sum_comp c (fun i => (Z i)^2)] using hZZ
  have hp := pair_energy (fun i => Y (b i)) (fun i => Z (c i)) hB hC h₁ h₂
  calc
    _ ≤ ∑ i, s*(Y (b i)*Z (c i)) := by
      apply sum_le_sum
      intro i _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hX _) (mul_nonneg (hY _) (hZ _))
    _ = s * ∑ i, Y (b i)*Z (c i) := (mul_sum ..).symm
    _ ≤ s*(B*C*δ) := mul_le_mul_of_nonneg_left hp hs
    _ = _ := by ring

end Erdos142Fourier
