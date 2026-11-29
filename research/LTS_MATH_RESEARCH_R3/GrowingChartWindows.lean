import UniformChartLoss
namespace LTS142.Charts
open Finset LTS142.Gap LTS142.ScaleLoss

theorem growing_exception_bound {k H h : ℕ} (hk : 3≤k) (hH : 1≤H) (hh : h≤2*H^2) (a : ℕ) :
    (localBad k a (H^8) h (1/(4*(H:ℝ)))).card≤72*H^7 := by
  let V := (localBad k a (H^8) h (1/(4*(H:ℝ)))).card
  have H1 : (1:ℝ)≤H := by exact_mod_cast hH
  have Hpos : (0:ℝ)<H := by linarith only [H1]
  have hreal : (h:ℝ)≤2*(H:ℝ)^2 := by exact_mod_cast hh
  have powle : (H:ℝ)^2≤(H:ℝ)^8 := pow_le_pow_right₀ H1 (by decide)
  have fourth : (1:ℝ)≤(H:ℝ)^4 := one_le_pow₀ H1
  have root : Real.sqrt (((H^8+h:ℕ):ℝ)*Real.log 2)≤2*(H:ℝ)^4 := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity,?_⟩
    have e := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg (α:=ℝ) (H^8+h))
    push_cast at e ⊢; nlinarith only [e,hreal,powle]
  have mass := uniform_exceptions hk a (H^8) h (1/(4*(H:ℝ)))
  change (V:ℝ)*(1/(4*(H:ℝ)))≤_ at mass
  have budget : Real.log 2+4*Real.sqrt (((H^8+h:ℕ):ℝ)*Real.log 2)≤9*(H:ℝ)^4 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),root,fourth]
  have upper := (mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg (α:=ℝ) h)).trans
    (mul_le_mul_of_nonneg_right hreal (by positivity : 0≤9*(H:ℝ)^4))
  have res := mass.trans upper
  rw [←div_eq_mul_one_div,div_le_iff₀ (by positivity)] at res
  have fin : (V:ℝ)≤72*(H:ℝ)^7 := by nlinarith only [res]
  change V≤72*H^7
  exact_mod_cast fin

theorem two_length_exceptions {H h : ℕ} (hH : 1≤H) (hh : h≤2*H^2) (a : ℕ) :
    ∃ E⊆range (H^8), E.card≤144*H^7 ∧ ∀ t∈range (H^8), t∉E →
      ∀ k∈({3,4}:Finset ℕ), loss k (a+t+h)-loss k (a+t)<1/(4*(H:ℝ)) := by
  let B := fun k => localBad k a (H^8) h (1/(4*(H:ℝ)))
  refine ⟨B 3 ∪ B 4,union_subset (filter_subset _ _) (filter_subset _ _),?_,?_⟩
  · have le := card_union_le (B 3) (B 4)
    have t := growing_exception_bound (by decide : 3≤3) hH hh a
    have f := growing_exception_bound (by decide : 3≤4) hH hh a
    change (B 3).card≤_ at t; change (B 4).card≤_ at f; omega
  intro t ht out k hk; simp only [mem_insert,mem_singleton] at hk
  by_contra! fail
  have inside : t∈B k := mem_filter.mpr ⟨ht,fail⟩
  rcases hk with rfl|rfl
  · exact out (mem_union_left _ inside)
  · exact out (mem_union_right _ inside)
end LTS142.Charts
