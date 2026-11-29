import RectangleDefect
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace LTS142.Rectangles
open Finset LTS142.Rulers

/-- The sum graph of a four-free set cannot contain a large almost-full
rectangle unless the ambient set has a correspondingly large three-free subset. -/
theorem stable_rectangle (A B C : Finset ℤ) {b : ℕ}
    (hf : NoFour (·∈A)) (ha : AlphaBound A b) (hb : 0<b) :
    (goodPairs A B C).card^2≤A.card*b*((goodPairs A B C).card+
      2*(badPairs A B C).card*min B.card C.card) := by
  classical
  let r (s : ℤ) := (row B C s).card
  let f (s : ℤ) := (clashes A (row B C s) s).card
  have cauchy := sum_sq_le_sum_mul_sum_of_sq_le_mul (R:=ℕ) A
    (r:=r) (f:=fun _ => 1) (g:=fun s => r s^2)
    (fun _ _ => by decide) (fun _ _ => Nat.zero_le _) (fun _ _ => by simp)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at cauchy
  have localBound := sum_le_sum (s:=A) (f:=fun s => r s^2) (g:=fun s => b*(r s+2*f s))
    (fun s hs => local_defect hs hf ha hb)
  rw [←mul_sum,sum_add_distrib,←mul_sum] at localBound
  have total : ∑ s ∈ A, r s=(goodPairs A B C).card := sum_rows _ _ _
  have defects := sum_clashes A B C
  change ∑ s ∈ A, f s≤_ at defects
  have v := Nat.mul_le_mul_left A.card localBound
  have w := Nat.mul_le_mul_left (A.card*b*2) defects
  rw [total] at cauchy v
  nlinarith only [cauchy,v,w]

theorem rectangle_product (A B C : Finset ℤ) {b : ℕ}
    (hf : NoFour (·∈A)) (ha : AlphaBound A b) (hb : 0<b)
    (full : ∀ u∈B, ∀ v∈C, u+v∈A) : B.card*C.card≤A.card*b := by
  classical
  have good : goodPairs A B C=B×ˢC := by
    apply filter_true_of_mem
    intro w hw
    exact full _ (mem_product.mp hw).1 _ (mem_product.mp hw).2
  have bad : badPairs A B C=∅ := by
    apply filter_eq_empty_iff.mpr; intro w hw; exact not_not.mpr
      (full _ (mem_product.mp hw).1 _ (mem_product.mp hw).2)
  have h := stable_rectangle A B C hf ha hb
  rw [good,bad,card_product,card_empty] at h
  simp only [mul_zero,zero_mul,add_zero,pow_two] at h
  by_cases h0 : B.card*C.card=0
  · simp [h0]
  · exact Nat.le_of_mul_le_mul_right h (Nat.pos_of_ne_zero h0)

end LTS142.Rectangles
