import RealPhases

namespace LTS142.RealPhases
open Finset Erdos142Fourier LTS142.Quadratic
open scoped ComplexConjugate
variable {p : ℕ} [NeZero p] (χ : Character p)

noncomputable def rd (f : ZMod p → ℂ) (k h v : ZMod p) (t : Bool) :=
  derivative χ (fun x => (rotated χ t k f x:ℂ)) h v

theorem two_components (z w : ℂ) :
    2*((z.re:ℂ)*w.re+(z.im:ℂ)*w.im)=z*conj w+conj z*w := by
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem mod_product (f : ZMod p → ℂ) (k h x : ZMod p) :
    modulate χ k f x*conj (modulate χ k f (x+h))=
      χ.val (-(k*h))*(f x*conj (f (x+h))) := by
  simp only [modulate,map_mul,χ.conj_neg]
  have eq := congrArg χ.val (show k*x+(-(k*(x+h)))= -(k*h) by ring)
  rw [χ.add] at eq
  linear_combination (f x*conj (f (x+h)))*eq

theorem mod_conj_product (f : ZMod p → ℂ) (k h x : ZMod p) :
    conj (modulate χ k f x)*modulate χ k f (x+h)=
      χ.val (k*h)*(conj (f x)*f (x+h)) := by
  simpa only [map_mul,χ.conj_neg,neg_neg,Complex.conj_conj] using congrArg (starRingEnd ℂ) (mod_product χ f k h x)

theorem two_derivatives (f : ZMod p → ℂ) (k h v : ZMod p) :
    2*(rd χ f k h v false+rd χ f k h v true)=χ.val (-(k*h))*derivative χ f h v+
      χ.val (k*h)*derivative χ (fun x => conj (f x)) h v := by
  simp only [rd,derivative,Complex.conj_ofReal,Complex.conj_conj,←sum_add_distrib,mul_sum]
  apply sum_congr rfl; intro x _
  let z := modulate χ k f x; let w := modulate χ k f (x+h)
  have two := two_components (modulate χ k f x) (modulate χ k f (x+h))
  rw [mod_product,mod_conj_product] at two
  change 2*((z.re:ℂ)*w.re*χ.val (v*x)+(z.im:ℂ)*w.im*χ.val (v*x))=_
  linear_combination χ.val (v*x)*two

theorem demodulate (f : ZMod p → ℂ) (k h v : ZMod p) :
    2*χ.val (k*h)*(rd χ f k h v false+rd χ f k h v true)=
      derivative χ f h v+χ.val ((2*h)*k)*derivative χ (fun x => conj (f x)) h v := by
  have one : χ.val (k*h)*χ.val (-(k*h))=1 := by rw [←χ.add,add_neg_cancel,χ.zero]
  have two : χ.val (k*h)*χ.val (k*h)=χ.val ((2*h)*k) := by rw [←χ.add]; congr 1; ring
  linear_combination χ.val (k*h)*two_derivatives χ f k h v + derivative χ f h v*one +
    derivative χ (fun x => conj (f x)) h v*two

theorem recover_nonzero (f : ZMod p → ℂ) (h v : ZMod p) (hh : 2*h≠0) :
    (p:ℂ)*derivative χ f h v=
      ∑ k, 2*χ.val (k*h)*(rd χ f k h v false+rd χ f k h v true) := by
  simp_rw [demodulate]; rw [sum_add_distrib,←sum_mul,χ.orth,if_neg hh]
  simp [ZMod.card]

theorem recover_zero (f : ZMod p → ℂ) (k v : ZMod p) :
    rd χ f k 0 v false+rd χ f k 0 v true=derivative χ f 0 v := by
  have z := two_derivatives χ f k 0 v
  have same : derivative χ (fun x => conj (f x)) 0 v=derivative χ f 0 v := by
    unfold derivative; simp only [add_zero,Complex.conj_conj]
    exact sum_congr rfl (fun x _ => by ring)
  rw [same] at z
  simp only [mul_zero,neg_zero,χ.zero,one_mul] at z
  linear_combination (1/2:ℂ)*z

end LTS142.RealPhases
