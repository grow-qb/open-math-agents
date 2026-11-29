import SignConcentration

namespace LTS142.Rounding
open Finset
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

theorem event_mean (g : I → ℝ) (P : (I → Bool) → Prop) [DecidablePred P] :
    prob g P=avg g (fun ω => if P ω then 1 else 0) := by
  classical
  simp only [prob,avg,mul_ite,sum_filter,mul_one,mul_zero]
  apply sum_congr rfl; intro ω _; by_cases h : P ω <;> simp [h]

theorem prob_union {g : I → ℝ} (hg : ∀ i, |g i|≤1) (P : J → (I → Bool) → Prop) :
    prob g (fun ω => ∃ j, P j ω)≤∑ j, prob g (P j) := by
  classical
  simp_rw [event_mean]; rw [←avg_sum]
  apply avg_mono hg; intro ω
  split_ifs with h
  · obtain ⟨j,hj⟩ := h
    have le := single_le_sum (f:=fun j => if P j ω then (1:ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) (mem_univ j)
    simpa only [if_pos hj] using le
  · exact sum_nonneg fun j _ => by split_ifs <;> norm_num

theorem family_tail {g : I → ℝ} (hg : ∀ i, |g i|≤1) (u : J → I → ℝ) (hu : ∀ j i, |u j i|≤1)
    {e : ℝ} (he : 0<e) (he' : e≤1) :
    prob g (fun ω => ∃ j, e*Fintype.card I≤noise g (u j) ω)≤
      Fintype.card J*Real.exp (-(Fintype.card I:ℝ)*e^2/16) := by
  apply (prob_union hg _).trans
  exact (sum_le_sum (fun j _ => tail hg (hu j) he he')).trans_eq (by simp)

theorem average_good {g : I → ℝ} (hg : ∀ i, |g i|≤1) (bad : (I → Bool) → Prop)
    (F : (I → Bool) → ℝ) (M L : ℝ) (hM : 0≤M) (hL : 0≤L)
    (bound : ∀ ω, F ω≤M) (mass : L+M*prob g bad<avg g F) :
    ∃ ω, ¬bad ω ∧ L<F ω := by
  classical
  by_contra! none
  have step := avg_mono hg (F:=F) (G:=fun ω => L+M*(if bad ω then 1 else 0)) (by
    intro ω; by_cases h : bad ω
    · rw [if_pos h,mul_one]; linarith only [bound ω,hL]
    · rw [if_neg h,mul_zero,add_zero]; exact none ω h)
  have ev := event_mean g bad
  change prob g bad=∑ ω, law g ω*(if bad ω then 1 else 0) at ev
  unfold avg at step
  simp only [mul_add,sum_add_distrib,←sum_mul,mul_left_comm (law g _) M,←mul_sum] at step
  rw [law_total,one_mul,←ev] at step
  exact (not_lt_of_ge step) mass

end LTS142.Rounding
