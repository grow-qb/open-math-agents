import RealMassTransfer
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace LTS142.Rounding
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

def sign (b : Bool) : ℝ := if b then 1 else -1
noncomputable def weight (g : I → ℝ) (i : I) (b : Bool) : ℝ := (1+sign b*g i)/2
noncomputable def law (g : I → ℝ) (ω : I → Bool) : ℝ := ∏ i, weight g i (ω i)
noncomputable def avg (g : I → ℝ) (F : (I → Bool) → ℝ) := ∑ ω, law g ω*F ω

theorem sign_abs (b : Bool) : |sign b|=1 := by cases b <;> norm_num [sign]

theorem weight_pos {g : I → ℝ} (hg : ∀ i, |g i|≤1) (i : I) (b : Bool) : 0≤weight g i b := by
  have z:=abs_le.mp (hg i); cases b <;> simp [weight,sign] <;> linarith

theorem weight_sum (g : I → ℝ) (i : I) : ∑ b, weight g i b=1 := by
  simp [weight,sign]; ring

theorem weight_mean (g : I → ℝ) (i : I) : ∑ b, weight g i b*sign b=g i := by
  simp [weight,sign]; ring

theorem law_pos {g : I → ℝ} (hg : ∀ i, |g i|≤1) (ω : I → Bool) : 0≤law g ω :=
  prod_nonneg fun i _ => weight_pos hg i _

theorem law_total (g : I → ℝ) : ∑ ω, law g ω=1 := by
  simp only [law,←Fintype.prod_sum,weight_sum,prod_const_one]

theorem product_mean (g : I → ℝ) (F : I → Bool → ℝ) :
    avg g (fun ω => ∏ i, F i (ω i))=∏ i, ∑ b, weight g i b*F i b := by
  simp only [avg,law,←prod_mul_distrib,Fintype.prod_sum]

theorem avg_mono {g : I → ℝ} (hg : ∀ i, |g i|≤1) {F G : (I → Bool) → ℝ}
    (le : ∀ ω, F ω≤G ω) : avg g F≤avg g G :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (le ω) (law_pos hg ω)

theorem avg_sum {J : Type*} (g : I → ℝ) (T : Finset J) (F : J → (I → Bool) → ℝ) :
    avg g (fun ω => ∑ j∈T, F j ω)=∑ j∈T, avg g (F j) := by
  unfold avg; simp only [mul_sum]; rw [sum_comm]

theorem avg_const (g : I → ℝ) (c : ℝ) : avg g (fun _ => c)=c := by
  rw [avg,←sum_mul,law_total,one_mul]

theorem pair_expectation (g : I → ℝ) {i j : I} (ne : i≠j) :
    avg g (fun ω => sign (ω i)*sign (ω j))=g i*g j := by
  classical
  let F (x : I) (b : Bool) := (if x=i then sign b else 1)*(if x=j then sign b else 1)
  have point (ω : I → Bool) : ∏ x, F x (ω x)=sign (ω i)*sign (ω j) := by
    unfold F; rw [prod_mul_distrib]; simp
  have marginal (x : I) : (∑ b, weight g x b*F x b)=(if x=i then g i else 1)*(if x=j then g j else 1) := by
    by_cases hi : x=i
    · subst x; simpa [F,ne] using weight_mean g i
    · by_cases hj : x=j
      · subst x; simpa [F,ne.symm] using weight_mean g j
      · simpa [F,hi,hj] using weight_sum g x
  have eq := product_mean g F
  simp_rw [point,marginal] at eq
  rw [prod_mul_distrib] at eq; simpa using eq

end LTS142.Rounding
