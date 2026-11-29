import ThinningMoments
namespace LTS142.Thinning
open Finset Erdos142Fourier
variable {p : ℕ} [Fact p.Prime] (χ : Character p)

def parameters (a d : ZMod p) (hd : d≠0) : (ZMod p × ZMod p) ≃ (ZMod p × ZMod p) where
  toFun w := (w.1*a+w.2,w.1*d)
  invFun w := (w.2/d,w.1-w.2/d*a)
  left_inv := by intro w; ext <;> simp [hd]
  right_inv := by intro w; ext <;> simp [hd]

noncomputable def atPoint (w : ZMod p × ZMod p) (x : ℕ) := profile χ (w.1*(x:ZMod p)+w.2)

theorem first_affine (hp : 6<p) (a : ℕ) :
    2*(∑ w : ZMod p × ZMod p, atPoint χ w a)=(p:ℝ)^2 := by
  have e := Equiv.sum_comp (parameters (a:ZMod p) 1 one_ne_zero) (fun z => profile χ z.1)
  change (∑ w : ZMod p × ZMod p, atPoint χ w a)=_ at e
  rw [e,Fintype.sum_prod_type]
  simp [←mul_sum]; linear_combination (p:ℝ)*sum_first χ hp

theorem third_affine (hp : 6<p) (a d : ℕ) (hd : 0<d) (hdp : d<p) :
    256*(∑ w : ZMod p × ZMod p, atPoint χ w a*atPoint χ w (a+d)*atPoint χ w (a+2*d))=31*(p:ℝ)^2 := by
  have ne : (d:ZMod p)≠0 := by
    intro h; have hv:=congrArg ZMod.val h; simp [ZMod.val_natCast,Nat.mod_eq_of_lt hdp] at hv; omega
  let f (z : ZMod p × ZMod p) := profile χ z.1*profile χ (z.1+z.2)*profile χ (z.1+2*z.2)
  have e := Equiv.sum_comp (parameters (a:ZMod p) d ne) f
  have row (w : ZMod p × ZMod p) : f (parameters (a:ZMod p) d ne w)=
      atPoint χ w a*atPoint χ w (a+d)*atPoint χ w (a+2*d) := by
    simp only [f,parameters,Equiv.coe_fn_mk,atPoint,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    rw [show w.1*(↑a+↑d)+w.2=w.1*↑a+w.2+w.1*↑d by ring,
        show w.1*(↑a+2*↑d)+w.2=w.1*↑a+w.2+2*(w.1*↑d) by ring]
  simp_rw [row] at e; rw [e,Fintype.sum_prod_type]; exact sum_third χ hp
end LTS142.Thinning
