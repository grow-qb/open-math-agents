import UniformGrid

/-! A translation gradient forces Fourier energy outside any fixed
low-phase band; no cardinality estimate for that band is used. -/
namespace Erdos142Fourier
open Finset Erdos142Direct
variable {p : ℕ} [NeZero p] (χ : Character p)

theorem wave_gradient (c : ZMod p→ℂ) (q x : ZMod p) :
    wave χ (fun j => c j*(χ.val (q*j)-1)) x = wave χ c (x+q)-wave χ c x := by
  unfold wave
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [mul_add,χ.add,mul_comm q j]
  ring

theorem gradient_energy (f : ZMod p→ℝ) (q : ZMod p) :
    (∑ x, (f (x+q)-f x)^2) = (p:ℝ)*∑ j, ‖hat χ (fun t => (f t:ℂ)) j‖^2*‖χ.val (q*j)-1‖^2 := by
  let c := hat χ fun t => (f t:ℂ)
  have hh := energy χ (fun j => c j*(χ.val (q*j)-1))
  simp only [wave_gradient,c,inversion,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,Complex.norm_mul,mul_pow] at hh
  exact hh

theorem gradient_upper_at (f : ZMod p→ℝ) (q : ZMod p) (U : Finset (ZMod p))
    (b : ℝ) (hU : ∀ j∈U, ‖χ.val (q*j)-1‖ ≤ b) :
    (∑ x, (f (x+q)-f x)^2) ≤ (p:ℝ)*(b^2*∑ j, ‖hat χ (fun t => (f t:ℂ)) j‖^2 +
      4*∑ j, ‖high U (hat χ (fun t => (f t:ℂ))) j‖^2) := by
  let c := hat χ fun t => (f t:ℂ)
  have hb (j : ZMod p) : ‖χ.val (q*j)-1‖≤2 := by
    calc _ ≤ ‖χ.val (q*j)‖+‖(1:ℂ)‖ := norm_sub_le ..
         _ = _ := by rw [χ.norm_one,norm_one]; norm_num
  have h (j) : ‖c j‖^2*‖χ.val (q*j)-1‖^2 ≤ b^2*‖c j‖^2+4*‖high U c j‖^2 := by
    by_cases hj : j∈U
    · have hh : ‖χ.val (q*j)-1‖^2≤b^2 := by gcongr; exact hU j hj
      have ht := mul_le_mul_of_nonneg_left hh (sq_nonneg ‖c j‖)
      simp only [high,if_pos hj,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero]
      nlinarith only [ht]
    · have hh : ‖χ.val (q*j)-1‖^2≤(2:ℝ)^2 := by gcongr; exact hb j
      have ht := mul_le_mul_of_nonneg_left hh (sq_nonneg ‖c j‖)
      simp only [high,if_neg hj]
      nlinarith only [ht,sq_nonneg ‖c j‖]
  have hs := sum_le_sum (s:=univ) fun j _ => h j
  simp only [sum_add_distrib,← mul_sum] at hs
  rw [gradient_energy]
  exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg p)

theorem gradient_upper (f : ZMod p→ℝ) (q : ZMod p) (U : Finset (ZMod p))
    (hU : ∀ j∈U, ‖χ.val (q*j)-1‖ ≤ 1/4) :
    (∑ x, (f (x+q)-f x)^2) ≤ (p:ℝ)*((1/16)*∑ j, ‖hat χ (fun t => (f t:ℂ)) j‖^2 +
      4*∑ j, ‖high U (hat χ (fun t => (f t:ℂ))) j‖^2) := by
  simpa only [show (1/4:ℝ)^2=1/16 by norm_num] using gradient_upper_at χ f q U (1/4) hU

end Erdos142Fourier

namespace Erdos142Window
open Finset Erdos142Direct Erdos142Fourier
variable {p : ℕ} [NeZero p]

/-- A set containing no four consecutive translates has an endpoint in
each occupied run within three steps. The gradient bound is sharp for
runs of length three separated by unoccupied sites. -/
theorem four_run_gradient (A : Finset (ZMod p)) (q : ZMod p)
    (h4 : ∀ x, x∈A → x+q∈A → x+2*q∈A → x+3*q∉A) :
    2*(A.card:ℝ)≤3*∑ x, (ind A (x+q)-ind A x)^2 := by
  let a := ind A
  let last := fun x => a x*(1-a (x+q))
  have cover (x) : a x≤last x+last (x+q)+last (x+2*q) := by
    have h := h4 x
    simp only [last,a,ind,show x+q+q=x+2*q by ring,show x+2*q+q=x+3*q by ring]
    split_ifs <;> norm_num
    exact h (by assumption) (by assumption) (by assumption) (by assumption)
  have hsum := sum_le_sum (s:=univ) fun x _ => cover x
  have hshift (t : ZMod p) : ∑ x, last (x+t)=∑ x,last x := Equiv.sum_comp (Equiv.addRight _) last
  simp only [sum_add_distrib,hshift] at hsum
  have hgrad (x) : (a (x+q)-a x)^2 = 2*last x+(a (x+q)-a x) := by
    simp only [last,a,ind]; split <;> split <;> norm_num
  have htr : ∑ x, a (x+q)=∑ x,a x := Equiv.sum_comp (Equiv.addRight _) a
  have hh := sum_congr (s₁:=univ) rfl (fun x _ => hgrad x)
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,htr,sub_self,add_zero] at hh
  change (∑ x, ind A x)≤_ at hsum
  rw [sum_ind] at hsum
  change 2*(A.card:ℝ)≤3*∑ x, (a (x+q)-a x)^2
  linarith

theorem interval_shift_energy {N q : ℕ} (hp : 1<p) (hN : N<p) :
    (∑ x, (ind (interval p N) (x+q)-ind (interval p N) x)^2) ≤ 4*(q:ℝ) := by
  let bad := badCenters (p:=p) N q
  have point (x : ZMod p) : (ind (interval p N) (x+q)-ind (interval p N) x)^2 ≤ ind bad x := by
    by_cases hx : x∈bad
    · simp only [ind,if_pos hx]; split <;> split <;> norm_num
    · have h := stable_baseline hp hN hx (t:=(q:ℤ)) ⟨by omega,by omega⟩
      simp only [Int.cast_natCast] at h
      simp only [ind,if_neg hx,h,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,le_refl]
  have hs := sum_le_sum (s:=univ) fun x _ => point x
  rw [sum_ind] at hs
  exact hs.trans (by exact_mod_cast card_bad (p:=p) N q)

end Erdos142Window
