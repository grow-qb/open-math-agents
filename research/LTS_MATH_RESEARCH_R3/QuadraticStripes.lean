import StandardPhase

namespace LTS142.Quadratic
open Finset Erdos142Fourier
open scoped ComplexConjugate
variable {p : ℕ} [NeZero p] (χ : Character p)

noncomputable def derivative (f : ZMod p → ℂ) (h v : ZMod p) :=
  ∑ x, f x*conj (f (x+h))*χ.val (v*x)

noncomputable def twist (a : ZMod p) (f : ZMod p → ℂ) (x : ZMod p) :=
  f x*χ.val (-a*x^2)

theorem twist_norm (a : ZMod p) (f : ZMod p → ℂ) (x : ZMod p) :
    ‖twist χ a f x‖=‖f x‖ := by simp [twist,norm_mul,χ.norm_one]

theorem untwist (a b h : ZMod p) (f : ZMod p → ℂ) :
    derivative χ (twist χ a f) h b=χ.val (a*h^2)*derivative χ f h (2*a*h+b) := by
  unfold derivative; rw [mul_sum]; apply sum_congr rfl; intro x _
  simp only [twist,map_mul,χ.conj_neg]
  have phases : χ.val (-a*x^2)*χ.val (-(-a*(x+h)^2))*χ.val (b*x)=χ.val (a*h^2)*χ.val ((2*a*h+b)*x) := by
    simp only [←χ.add]; congr 1; ring
  linear_combination (f x*conj (f (x+h)))*phases

theorem derivative_of_waves (c : ZMod p → ℂ) (b h : ZMod p) :
    derivative χ (wave χ c) h b=(p:ℂ)*wave χ (fun i => c (i-b)*conj (c i)) (-h) := by
  classical
  have one (i j : ZMod p) : (∑ x, (c j*χ.val (j*x))*conj (c i*χ.val (i*(x+h)))*χ.val (b*x))=
      if j=i-b then (c j*conj (c i))*χ.val (i*(-h))*(p:ℂ) else 0 := by
    calc
      _ = (c j*conj (c i))*χ.val (i*(-h)) * ∑ x, χ.val ((j-i+b)*x) := by
        rw [mul_sum]; apply sum_congr rfl; intro x _
        simp only [map_mul,χ.conj_neg]
        have e := congrArg χ.val (show j*x+(-(i*(x+h)))+b*x=i*(-h)+(j-i+b)*x by ring)
        simp only [χ.add] at e
        linear_combination (c j*conj (c i))*e
      _ = _ := by
        rw [χ.orth]; by_cases he : j=i-b
        · rw [if_pos he,if_pos (by rw [he]; ring)]
        · rw [if_neg he,if_neg (by intro u; apply he; linear_combination u),mul_zero]
  let F (x i j : ZMod p) := (c j*χ.val (j*x))*conj (c i*χ.val (i*(x+h)))*χ.val (b*x)
  calc
    _ = ∑ x, ∑ i, ∑ j, F x i j := by
      unfold derivative wave F
      apply sum_congr rfl; intro x _
      simp only [map_sum,mul_sum,sum_mul]
    _ = ∑ i, ∑ j, ∑ x, F x i j := by rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_comm]
    _ = _ := by
      simp only [F,one]; simp [wave,mul_sum,mul_comm,mul_left_comm,mul_assoc]

/-- The squared ambiguity mass along one entire affine line is precisely
a shifted autocorrelation of the twisted power spectrum. -/
theorem affine_stripe (a b : ZMod p) (f : ZMod p → ℂ) :
    (∑ h, ‖derivative χ f h (2*a*h+b)‖^2)=(p:ℝ)^3*
    ∑ i, ‖hat χ (twist χ a f) (i-b)‖^2*‖hat χ (twist χ a f) i‖^2 := by
  let g := twist χ a f
  let c := hat χ g
  have recon : wave χ c=g := funext (inversion χ g)
  let d (i : ZMod p) := c (i-b)*conj (c i)
  have one (h : ZMod p) : ‖derivative χ f h (2*a*h+b)‖^2=(p:ℝ)^2*‖wave χ d (-h)‖^2 := by
    have he := congrArg norm (untwist χ a b h f)
    simp only [norm_mul,χ.norm_one,one_mul] at he
    rw [←he]; change ‖derivative χ g h b‖^2=_
    rw [←recon,derivative_of_waves]
    simp [d,norm_mul,mul_pow]
  simp_rw [one]; rw [←mul_sum]
  have negSum := Equiv.sum_comp (Equiv.neg (ZMod p)) (fun h => ‖wave χ d h‖^2)
  simp only [Equiv.neg_apply] at negSum
  rw [negSum,energy χ d]
  simp [d,c,g,norm_mul,mul_pow]; ring

end LTS142.Quadratic
