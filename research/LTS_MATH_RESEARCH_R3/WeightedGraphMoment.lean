import GraphFourthAverage
namespace LTS142.FrequencyGraph
open Finset

theorem weighted_power {ι : Type*} [Fintype ι] (a v : ι → ℝ) (pos : ∀ i, 0≤a i) :
    (∑ i, a i*v i)^4≤(∑ i,a i)^3*∑ i,a i*v i^4 := by
  have cs (g : ι → ℝ) : (∑ i,a i*g i)^2≤(∑ i,a i)*∑ i,a i*g i^2 := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => pos i) (fun i _ => mul_nonneg (pos i) (sq_nonneg _))
    intro i _; exact le_of_eq (by ring)
  have s := pow_le_pow_left₀ (sq_nonneg _) (cs v) 2
  have m := mul_le_mul_of_nonneg_left (cs (fun i => v i^2)) (sq_nonneg (∑ i,a i))
  simp_rw [←pow_mul] at m; norm_num at m
  nlinarith only [s,m]
end LTS142.FrequencyGraph
