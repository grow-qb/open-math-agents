import RatioPlateaux
import RationalArcCriterion
namespace LTS142.Charts
open Finset LTS142.Gap

theorem score_on_test_lengths {H : ℕ} (one : 1≤H) (a : ℕ) {t : ℕ} (ht : t<H^8) :
    cubicScore (2^a)-33*(H:ℝ)^4≤cubicScore (testLength H (a+t)) := by
  let h := 2*H^2
  let X := testLength H (a+t)
  let Y := 2^(a+(t+h))
  obtain ⟨bp,width,low,high⟩:=block_dimensions H
  have Xpos : 0<X := by dsimp [X,testLength]; have := H.factorial_pos; positivity
  have decomp : Y=2^h*2^(a+t) := by dsimp [Y]; rw [←pow_add]; congr 1; omega
  have flo : X≤Y := by rw [decomp]; exact Nat.mul_le_mul_right _ low
  have cei : Y≤2*X := by rw [decomp]; simpa [X,testLength,mul_assoc] using Nat.mul_le_mul_right (2^(a+t)) high
  have hR : (1:ℝ)≤H := by exact_mod_cast one
  have hp := pow_le_pow_right₀ hR (by decide : 2≤8)
  have tr : (t:ℝ)≤(H:ℝ)^8 := by exact_mod_cast ht.le
  have root : Real.sqrt (((t+h:ℕ):ℝ)*Real.log 2)≤2*(H:ℝ)^4 := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity,?_⟩
    have cap := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg (α:=ℝ) (t+h))
    dsimp only [h] at cap ⊢; push_cast at cap ⊢; nlinarith only [hp,tr,cap]
  have jump := (abs_le.mp (score_increment a (t+h))).1
  have fin := half_length_score Xpos flo cei
  change cubicScore Y-3*Real.log 2≤cubicScore X at fin
  change -(3*_)≤cubicScore Y-cubicScore (2^a) at jump
  have four : (1:ℝ)≤(H:ℝ)^4 := one_le_pow₀ hR
  change _≤cubicScore X
  linarith only [jump,fin,root,four,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem uniform_high_score_window {H : ℕ} (one : 1≤H) (a : ℕ) :
    ∃ E⊆range (H^8), E.card≤144*H^7 ∧ ∀ t∈range (H^8), t∉E →
      uniformLength H H H (testLength H (a+t)) ∧
      cubicScore (2^a)-33*(H:ℝ)^4≤cubicScore (testLength H (a+t)) := by
  obtain ⟨E,sub,card,good⟩:=growing_major_arcs one a
  exact ⟨E,sub,card,fun t ht miss => ⟨good t ht miss,score_on_test_lengths one a (mem_range.mp ht)⟩⟩
end LTS142.Charts
