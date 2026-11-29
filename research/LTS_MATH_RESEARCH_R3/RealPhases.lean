import LocalQuadraticObstruction

namespace LTS142.RealPhases
open Finset Erdos142Fourier LTS142.Quadratic
open scoped ComplexConjugate
variable {p : ℕ} [NeZero p] (χ : Character p)

noncomputable def modulate (k : ZMod p) (f : ZMod p → ℂ) (x : ZMod p) := χ.val (k*x)*f x

noncomputable def chirp (f : ZMod p → ℂ) (a b : ZMod p) := hat χ (twist χ a f) b

theorem chirp_sum (f : ZMod p → ℂ) (a b : ZMod p) :
    chirp χ f a b=(p:ℂ)⁻¹*∑ x, f x*χ.val (-a*x^2-b*x) := by
  simp only [chirp,hat,twist,mul_assoc,←χ.add,sub_eq_add_neg]

theorem chirp_modulate (f : ZMod p → ℂ) (a b k : ZMod p) :
    chirp χ (modulate χ k f) a b=chirp χ f a (b-k) := by
  rw [chirp_sum,chirp_sum]; congr 1; apply sum_congr rfl; intro x _
  rw [modulate,mul_comm (χ.val _) (f x),mul_assoc,←χ.add]; congr 2; ring

theorem chirp_conj (f : ZMod p → ℂ) (a b : ZMod p) :
    chirp χ (fun x => conj (f x)) a b=conj (chirp χ f (-a) (-b)) := by
  simp only [chirp_sum,map_mul,map_inv₀,map_natCast,map_sum,χ.conj_neg]
  congr 1; apply sum_congr rfl; intro x _; congr 2; ring

noncomputable def component (t : Bool) (z : ℂ) : ℝ := if t then z.im else z.re

noncomputable def rotated (t : Bool) (k : ZMod p) (f : ZMod p → ℂ) (x : ZMod p) : ℝ :=
  component t (modulate χ k f x)

theorem component_bound (t : Bool) (z : ℂ) : |component t z|≤‖z‖ := by
  cases t
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

theorem rotated_bound {f : ZMod p → ℂ} (hf : ∀ x, ‖f x‖≤1) (t k x) :
    |rotated χ t k f x|≤1 := by
  apply (component_bound _ _).trans
  simp [modulate,χ.norm_one,hf]

noncomputable def factor (t : Bool) : ℂ := if t then Complex.I else 1

theorem component_repr (t : Bool) (z : ℂ) :
    2*(component t z:ℂ)=conj (factor t)*z+factor t*conj z := by
  cases t <;> apply Complex.ext <;> simp [component,factor,Complex.mul_re,Complex.mul_im] <;> ring

theorem rotated_chirp (f : ZMod p → ℂ) (t : Bool) (k a b : ZMod p) :
    2*chirp χ (fun x => (rotated χ t k f x:ℂ)) a b=
      conj (factor t)*chirp χ f a (b-k)+factor t*conj (chirp χ f (-a) (-b-k)) := by
  rw [←chirp_modulate χ f a b k,←chirp_modulate χ f (-a) (-b) k,←chirp_conj]
  simp only [chirp_sum]; let g := modulate χ k f
  have row (x : ZMod p) :
      2*((rotated χ t k f x:ℂ)*χ.val (-a*x^2-b*x))=
        conj (factor t)*(g x*χ.val (-a*x^2-b*x))+factor t*(conj (g x)*χ.val (-a*x^2-b*x)) := by
    change 2*((component t (g x):ℂ)*_) = _
    linear_combination χ.val (-a*x^2-b*x)*component_repr t (g x)
  have z := congrArg (fun n : ℂ => (p:ℂ)⁻¹*n) (sum_congr (show (univ:Finset (ZMod p))=univ from rfl) (fun x _ => row x))
  simp only [sum_add_distrib,←mul_sum] at z
  dsimp only [g] at z; linear_combination z

theorem rotated_weak {f : ZMod p → ℂ} {K : ℝ} (hk : 0≤K)
    (weak : ∀ a b, K*‖chirp χ f a b‖≤2) (t k a b) :
    K*‖chirp χ (fun x => (rotated χ t k f x:ℂ)) a b‖≤2 := by
  have ef : ‖factor t‖=1 := by cases t <;> simp [factor]
  have n := congrArg norm (rotated_chirp χ f t k a b)
  have h := n.le.trans (norm_add_le _ _)
  simp only [norm_mul,Complex.norm_conj,ef,one_mul,Complex.norm_ofNat] at h
  nlinarith only [mul_le_mul_of_nonneg_left h hk,weak a (b-k),weak (-a) (-b-k)]

end LTS142.RealPhases
