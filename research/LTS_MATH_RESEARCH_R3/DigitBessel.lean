import DigitChirp
import Mathlib.Algebra.Field.ZMod

namespace LTS142.DigitBox
open Finset Erdos142Fourier LTS142.Quadratic
variable {p : ℕ} [NeZero p] (χ : Character p)

theorem coefficient_energy {m : ℕ} (room : 16*m^2≤p) (a : ZMod p) :
    (∑ b, ‖coefficient χ m a b‖^2)≤(p:ℝ)^2 := by
  simp_rw [←coeff_is_hat, norm_mul,mul_pow,Complex.norm_natCast,←mul_sum]
  have h := twist_power χ (signal_bounded χ room) a
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_one _)

theorem small_sample {m t : ℕ} (ht : 0<t) (room : 16*m^2≤p) (a : ZMod p)
    (freq : Fin t → ZMod p) (inj : Function.Injective freq) :
    ∃ i : Fin t, (t:ℝ)*‖coefficient χ m a (freq i)‖^2≤(p:ℝ)^2 := by
  classical
  let : NeZero t := ⟨ht.ne'⟩
  obtain ⟨i,hi,best⟩ := (univ : Finset (Fin t)).exists_min_image
    (fun i => ‖coefficient χ m a (freq i)‖^2) univ_nonempty
  have h := sum_le_sum (s:=univ) (fun j hj => best j hj)
  have sub := sum_le_sum_of_subset_of_nonneg (f:=fun b => ‖coefficient χ m a b‖^2)
    (subset_univ (univ.image freq)) (fun _ _ _ => sq_nonneg _)
  rw [sum_image (fun x _ y _ e => inj e)] at sub
  exact ⟨i,(by simpa using h : (t:ℝ)*‖coefficient χ m a (freq i)‖^2≤_).trans
    (sub.trans (coefficient_energy χ room a))⟩

/-- One coordinate axis always yields t distinct linear frequencies for a
fixed global chirp. Low-digit shifts suffice for a nonzero quadratic term. -/
theorem uniform_chirp [Fact p.Prime] {m t : ℕ} (ht : 0<t) (htp : t≤p) (hp : 2<p)
    (room : 16*m^2≤p) (a b : ZMod p) :
    ∃ y : ℝ, 0≤y ∧ (t:ℝ)*y^2≤(p:ℝ)^2 ∧
      ‖coefficient χ m a b‖≤y+2*m*t+(m:ℝ)^2*(2*t*m)*‖χ.val 1-1‖ := by
  have two : (2:ZMod p)≠0 := by
    intro e; have z := small_cast_inj (p:=p) hp (show 0<p by omega) (show ((2:ℕ):ZMod p)=(0:ℕ) by simpa using e); omega
  have lift {u v : Fin t} (eq : (u.val:ZMod p)=v.val) : u=v :=
    Fin.ext (small_cast_inj (u.isLt.trans_le htp) (v.isLt.trans_le htp) eq)
  by_cases zero : a=0
  · subst a
    let freq (i : Fin t) := b-2*(i.val:ZMod p)
    have inj : Function.Injective freq := fun i j e => lift (mul_left_cancel₀ two (sub_right_inj.mp e))
    obtain ⟨i,h⟩ := small_sample χ ht room 0 freq inj
    refine ⟨_,norm_nonneg _,h,?_⟩
    have v := shift_coefficient χ m 0 i.val 0 b
    simp only [mul_zero,zero_mul,add_zero,Nat.cast_zero,zero_add] at v
    change ‖coefficient χ m 0 b‖≤‖coefficient χ m 0 (b-2*(i.val:ZMod p))‖+_+_
    exact v.trans (by gcongr <;> exact_mod_cast i.isLt.le)
  · let freq (i : Fin t) := b+(2*a)*(i.val:ZMod p)
    have inj : Function.Injective freq := fun i j e => lift (mul_left_cancel₀ (mul_ne_zero two zero) (add_left_cancel e))
    obtain ⟨i,h⟩ := small_sample χ ht room a freq inj
    refine ⟨_,norm_nonneg _,h,?_⟩
    have v := shift_coefficient χ m i.val 0 a b
    simp only [place,Nat.cast_zero,mul_zero,sub_zero,add_zero,zero_mul] at v
    change ‖coefficient χ m a b‖≤‖coefficient χ m a (b+(2*a)*(i.val:ZMod p))‖+_+_
    apply v.trans
    have sz : (i.val:ℝ)≤t := by exact_mod_cast i.isLt.le
    have pos : 0≤(m:ℝ)^2*(2*t*m)*‖χ.val 1-1‖ := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left sz (by positivity : 0≤2*(m:ℝ)),pos]

end LTS142.DigitBox
