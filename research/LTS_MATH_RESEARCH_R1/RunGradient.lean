import GradientComb

namespace Erdos142Window
open Finset Erdos142Direct
variable {p : ℕ} [NeZero p]

/-- A run of occupied sites must meet a right endpoint within K steps
if no (K+1)-term progression of this step exists. -/
theorem run_gradient (A : Finset (ZMod p)) (q : ZMod p) (K : ℕ)
    (hfree : ∀ x, ¬∀ i≤K, x+(i:ZMod p)*q∈A) :
    2*(A.card:ℝ) ≤ (K:ℝ)*∑ x, (ind A (x+q)-ind A x)^2 := by
  let a := ind A
  let stop := fun x => a x*(1-a (x+q))
  have hn (x) : 0≤stop x := by unfold stop a ind; split <;> split <;> norm_num
  have hcover (x) : a x≤∑ i∈range K, stop (x+(i:ZMod p)*q) := by
    by_cases hx : x∈A
    · have hex : ∃ i<K, x+(i:ZMod p)*q∈A ∧ x+((i+1:ℕ):ZMod p)*q∉A := by
        by_contra! he
        apply hfree x
        intro i hi
        induction i with
        | zero => simpa using hx
        | succ i ih => exact he i (by omega) (ih (by omega))
      obtain ⟨i,hi,h₁,h₂⟩ := hex
      have hs : stop (x+(i:ZMod p)*q)=1 := by
        have he : x+(i:ZMod p)*q+q=x+((i+1:ℕ):ZMod p)*q := by push_cast; ring
        simp only [stop,a,ind,if_pos h₁,he,if_neg h₂,sub_zero,mul_one]
      simpa only [a,ind,if_pos hx,hs] using
        (single_le_sum (f:=fun j : ℕ => stop (x+(j:ZMod p)*q)) (fun _ _ => hn _) (mem_range.mpr hi))
    · simp only [a,ind,if_neg hx]; exact sum_nonneg fun _ _ => hn _
  have hsum := sum_le_sum (s:=univ) fun x _ => hcover x
  have hshift (t : ZMod p) : ∑ x, stop (x+t)=∑ x,stop x := Equiv.sum_comp (Equiv.addRight _) stop
  rw [sum_comm] at hsum
  simp only [hshift,sum_const,card_range,nsmul_eq_mul] at hsum
  have hgrad (x) : (a (x+q)-a x)^2 = 2*stop x+(a (x+q)-a x) := by
    simp only [stop,a,ind]; split <;> split <;> norm_num
  have htr : ∑ x, a (x+q)=∑ x,a x := Equiv.sum_comp (Equiv.addRight _) a
  have he := sum_congr (s₁:=univ) rfl fun x _ => hgrad x
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,htr,sub_self,add_zero] at he
  change (∑ x, ind A x)≤_ at hsum
  rw [sum_ind] at hsum
  change 2*(A.card:ℝ) ≤ (K:ℝ)*∑ x, (a (x+q)-a x)^2
  rw [he]; nlinarith only [hsum]

end Erdos142Window
