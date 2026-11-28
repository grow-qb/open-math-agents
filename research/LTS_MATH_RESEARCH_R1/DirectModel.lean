import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! The real-space lower bound for the signed major-frequency model. -/
namespace Erdos142Direct
open Finset

theorem product_lower {b e x y z : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e)
    (hx : |x-b| ≤ e) (hy : |y-b| ≤ e) (hz : |z-b| ≤ e) :
    b^3/8-28*e^3 ≤ x*y*z := by
  obtain ⟨xl,xu⟩ := abs_le.mp hx
  obtain ⟨yl,yu⟩ := abs_le.mp hy
  obtain ⟨zl,zu⟩ := abs_le.mp hz
  by_cases h : 2*e ≤ b
  · have hxy : 0 ≤ x*y := mul_nonneg (by linarith) (by linarith)
    have hh : b/2*(b/2)*(b/2) ≤ x*y*z := by gcongr <;> linarith
    nlinarith [pow_nonneg he 3]
  · have h₁ : |x| ≤ 3*e := abs_le.mpr ⟨by linarith, by linarith⟩
    have h₂ : |y| ≤ 3*e := abs_le.mpr ⟨by linarith, by linarith⟩
    have h₃ : |z| ≤ 3*e := abs_le.mpr ⟨by linarith, by linarith⟩
    have habs : |x*y*z| ≤ 3*e*(3*e)*(3*e) := by rw [abs_mul, abs_mul]; gcongr
    have ht := (abs_le.mp habs).1
    have hb' : b^3 ≤ (2*e)^3 := by gcongr; linarith
    nlinarith only [ht,hb']

theorem cubic_sum_lower {ι : Type*} [Fintype ι] (B : ι → ℝ) (δ : ℝ)
    (hb : ∀ i, 0 ≤ B i) (hd : 0 ≤ δ)
    (hmean : ∑ i, B i = (Fintype.card ι : ℝ)*δ) :
    (Fintype.card ι : ℝ)*δ^3 ≤ ∑ i, (B i)^3 := by
  have h := sum_nonneg (s := (univ : Finset ι)) (f := fun i => (B i-δ)^2*(B i+2*δ))
    (fun i _ => mul_nonneg (sq_nonneg _) (by linarith [hb i]))
  have hpoly (i : ι) : (B i-δ)^2*(B i+2*δ) = (B i)^3 - 3*δ^2*B i + 2*δ^3 := by ring
  simp only [hpoly, sum_add_distrib, sum_sub_distrib, ← mul_sum, hmean,
    sum_const, card_univ, nsmul_eq_mul] at h
  nlinarith only [h]

/-- The error bound depends cubically on local oscillation. It tolerates a
small set of centers where the interval indicator crosses a boundary. -/
theorem model_sum_lower {ι : Type*} [Fintype ι] (B E X Y Z : ι → ℝ) (δ : ℝ)
    (hb : ∀ i, 0 ≤ B i) (he : ∀ i, 0 ≤ E i) (hd : 0 ≤ δ)
    (hmean : ∑ i, B i = (Fintype.card ι : ℝ)*δ)
    (hx : ∀ i, |X i-B i| ≤ E i) (hy : ∀ i, |Y i-B i| ≤ E i)
    (hz : ∀ i, |Z i-B i| ≤ E i) :
    (Fintype.card ι : ℝ)*δ^3/8 - 28*∑ i, (E i)^3 ≤ ∑ i, X i*Y i*Z i := by
  have h := sum_le_sum (s := (univ : Finset ι))
    (fun i _ => product_lower (hb i) (he i) (hx i) (hy i) (hz i))
  simp only [sum_sub_distrib, div_eq_mul_inv, ← sum_mul, ← mul_sum] at h
  linarith [cubic_sum_lower B δ hb hd hmean]

theorem boundary_budget {ι : Type*} [Fintype ι] [DecidableEq ι] (bad : Finset ι) (α : ℝ)
    (ha : 0 ≤ α)
    (hbad : (bad.card : ℝ) ≤ 6/10^9 * (Fintype.card ι : ℝ)) :
    (∑ i, (if i ∈ bad then 2*α else α/1000)^3) ≤
      (Fintype.card ι : ℝ)*α^3 * (49/10^9) := by
  have h : (∑ i, (if i ∈ bad then 2*α else α/1000)^3) ≤
      ∑ i, ((α/1000)^3 + (if i ∈ bad then (2*α)^3 else 0)) := by
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ bad
    · simp [hi]; positivity
    · simp [hi]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    sum_ite_mem, univ_inter] at h
  have h' := mul_le_mul_of_nonneg_right hbad (show 0 ≤ (2*α)^3 by positivity)
  nlinarith only [h,h']

theorem model_average_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bad : Finset ι) (B X Y Z : ι → ℝ) (α δ : ℝ)
    (ha : 0 ≤ α) (hd : 0 ≤ δ) (had : α ≤ 4*δ)
    (hb : ∀ i, 0 ≤ B i) (hmean : ∑ i, B i = (Fintype.card ι : ℝ)*δ)
    (hbad : (bad.card : ℝ) ≤ 6/10^9 * (Fintype.card ι : ℝ))
    (hclose : ∀ i, let e := if i ∈ bad then 2*α else α/1000
      |X i-B i| ≤ e ∧ |Y i-B i| ≤ e ∧ |Z i-B i| ≤ e) :
    (Fintype.card ι : ℝ)*δ^3/10 ≤ ∑ i, X i*Y i*Z i := by
  let E := fun i => if i ∈ bad then 2*α else α/1000
  have he (i) : 0 ≤ E i := by dsimp [E]; split <;> positivity
  have h := model_sum_lower B E X Y Z δ hb he hd hmean
    (fun i => (hclose i).1) (fun i => (hclose i).2.1) (fun i => (hclose i).2.2)
  have hbudget : ∑ i, (E i)^3 ≤ _ := boundary_budget bad α ha hbad
  have hp : 0 ≤ (Fintype.card ι : ℝ) := by positivity
  have hcube : α^3 ≤ (4*δ)^3 := by gcongr
  have hsize := mul_le_mul_of_nonneg_left hcube hp
  nlinarith only [h,hbudget,hsize,mul_nonneg hp (pow_nonneg hd 3)]

end Erdos142Direct
