import BernoulliSigns

namespace LTS142.Minimizers
open Finset LTS142.Rounding
variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]

theorem cube_jensen (P X : Ω → ℝ) (pos : ∀ w, 0≤P w) (mass : ∑ w, P w=1)
    (hx : ∀ w, 0≤X w) :
    (∑ w, P w*X w)^3≤∑ w, P w*(X w)^3 := by
  let m := ∑ w, P w*X w
  have hm : 0≤m := sum_nonneg fun w _ => mul_nonneg (pos w) (hx w)
  have point (w : Ω) : 3*m^2*X w≤(X w)^3+2*m^3 := by
    nlinarith only [mul_nonneg (sq_nonneg (X w-m)) (add_nonneg (hx w) (by linarith : 0≤2*m))]
  have total := sum_le_sum (s:=univ) (fun w _ => mul_le_mul_of_nonneg_left (point w) (pos w))
  simp_rw [mul_add,sum_add_distrib,mul_left_comm (P _) (3*m^2),←mul_sum,←sum_mul,mass,one_mul] at total
  change 3*m^2*m≤(∑ w, P w*X w^3)+2*m^3 at total
  change m^3≤_; linarith only [show 3*m^3≤(∑ w, P w*X w^3)+2*m^3 by nlinarith only [total]]

def bit (b : Bool) : ℝ := if b then 1 else 0

theorem expected_product (w : I → ℝ) (B : Finset I) :
    avg (fun i => 2*w i-1) (fun ω => ∏ i∈B, bit (ω i))=∏ i∈B, w i := by
  classical
  let g (i : I) := 2*w i-1
  let F (i : I) (b : Bool) := if i∈B then bit b else 1
  have shape (ω : I → Bool) : (∏ i, F i (ω i))=∏ i∈B, bit (ω i) := by
    simp [F,prod_ite_mem]
  have one (i : I) : (∑ b, weight g i b*F i b)=if i∈B then w i else 1 := by
    by_cases hi : i∈B
    · simp [F,hi,bit,weight,g,sign]
    · simpa [F,hi] using weight_sum g i
  have h := product_mean g F
  simp_rw [shape,one] at h
  simpa [prod_ite_mem,g] using h

noncomputable def population (w : I → ℝ) := ∑ i, w i
variable {J : Type*}

noncomputable def edges (T : Finset J) (E : J → Finset I) (w : I → ℝ) := ∑ B∈T, ∏ i∈E B, w i

theorem weighted_minimality (T : Finset J) (E : J → Finset I) {C D : ℝ} (hc : 0≤C) (hd : 0≤D)
    (H : ∀ ω : I → Bool, C*(population (fun i => bit (ω i)))^3≤
      D*(population (fun i => bit (ω i))+edges T E (fun i => bit (ω i))))
    (w : I → ℝ) (hw : ∀ i, 0≤w i ∧ w i≤1) :
    C*(population w)^3≤D*(population w+edges T E w) := by
  let g (i : I) := 2*w i-1
  have hg (i : I) : |g i|≤1 := by dsimp [g]; have := hw i; rw [abs_le]; constructor <;> linarith
  let X (ω : I → Bool) := population (fun i => bit (ω i))
  let Y (ω : I → Bool) := edges T E (fun i => bit (ω i))
  have mx : avg g X=population w := by
    change avg g (fun ω => ∑ i, bit (ω i))=_
    rw [avg_sum]; apply sum_congr rfl; intro i _
    simpa [g] using expected_product w {i}
  have my : avg g Y=edges T E w := by
    change avg g (fun ω => ∑ B∈T, ∏ i∈E B, bit (ω i))=_
    rw [avg_sum]; exact sum_congr rfl (fun B _ => expected_product w (E B))
  have j := cube_jensen (law g) X (law_pos hg) (law_total g) (by
    intro ω; apply sum_nonneg; intro i _; dsimp [bit]; split <;> norm_num)
  change (avg g X)^3≤avg g (fun ω => X ω^3) at j
  have u := avg_mono hg H
  unfold avg at u
  simp_rw [mul_left_comm (law g _) C,mul_left_comm (law g _) D,←mul_sum,mul_add,sum_add_distrib] at u
  change C*avg g (fun ω => X ω^3)≤D*(avg g X+avg g Y) at u
  rw [mx,my] at u; rw [mx] at j
  exact (mul_le_mul_of_nonneg_left j hc).trans u

end LTS142.Minimizers
