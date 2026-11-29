import SelectedGraphSpectrum
namespace LTS142.FrequencyGraph
open Finset Erdos142Fourier
variable {p : ℕ} [NeZero p] (χ : Character p)
noncomputable def meanSquare (f : ZMod p → ℝ) := (∑ x, f x^2)/(p:ℝ)
noncomputable def weight (f : ZMod p → ℝ) (t z : ZMod p) := ‖hat χ (slice f t) z‖^2

theorem mean_total (f : ZMod p → ℝ) : (p:ℝ)*meanSquare f=∑ x, f x^2 := by
  unfold meanSquare; field_simp [show (p:ℝ)≠0 by exact_mod_cast NeZero.ne p]

theorem ambiguity_peak (f : ZMod p → ℝ) (t z : ZMod p) : weight χ f t z≤meanSquare f^2 := by
  have pp : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  have h (x : ZMod p) : 2*‖slice f t x*χ.val (-(z*x))‖≤f x^2+f (x+t)^2 := by
    simp only [norm_mul,χ.norm_one,mul_one,slice,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    nlinarith only [sq_nonneg (|f x|-|f (x+t)|),sq_abs (f x),sq_abs (f (x+t))]
  have ab := sum_le_sum (s:=univ) (fun x _ => h x)
  rw [←mul_sum,sum_add_distrib] at ab
  have perm := Equiv.sum_comp (Equiv.addRight t) (fun x => f x^2)
  change (∑ x, f (x+t)^2)=_ at perm
  rw [perm] at ab
  have tri := norm_sum_le (univ : Finset (ZMod p)) (fun x => slice f t x*χ.val (-(z*x)))
  have high : ‖hat χ (slice f t) z‖≤meanSquare f := by
    unfold hat meanSquare; rw [norm_mul,norm_inv,Complex.norm_natCast,inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ pp.le; linarith only [tri,ab]
  exact pow_le_pow_left₀ (norm_nonneg _) high 2

theorem ambiguity_total (f : ZMod p → ℝ) :
    (∑ t : ZMod p,∑ z : ZMod p, weight χ f t z)=(p:ℝ)*meanSquare f^2 := by
  have row (t : ZMod p) : (p:ℝ)*(∑ z,weight χ f t z)=∑ x, f x^2*f (x+t)^2 := by
    dsimp only [weight]; rw [←parseval χ]
    apply sum_congr rfl; intro x _
    simp [slice,Complex.norm_real,Real.norm_eq_abs,abs_mul,mul_pow]
  have S := mean_total f
  have tot := congrArg (fun u : ZMod p → ℝ => ∑ t, u t) (funext row)
  rw [←mul_sum] at tot
  conv at tot => rhs; rw [sum_comm]
  have one (x : ZMod p) : (∑ t, f (x+t)^2)=∑ t,f t^2 := Equiv.sum_comp (Equiv.addLeft x) (fun t => f t^2)
  simp_rw [←mul_sum,one] at tot
  rw [←sum_mul,←S] at tot
  have pp : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  apply mul_left_cancel₀ pp.ne'; nlinarith only [tot]
end LTS142.FrequencyGraph
