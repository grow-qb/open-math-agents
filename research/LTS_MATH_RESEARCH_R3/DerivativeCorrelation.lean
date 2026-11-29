import FrequencyGraphMoment
namespace LTS142.FrequencyGraph
open Finset Erdos142Fourier
open scoped ComplexConjugate
variable {p : ℕ} [NeZero p] (χ : Character p)

noncomputable def raw (f : ZMod p → ℝ) (h v : ZMod p) := ∑ x : ZMod p, ((f x*f (x+h):ℝ):ℂ)*χ.val (x*v)
noncomputable def slice (f : ZMod p → ℝ) (t x : ZMod p) : ℂ := (f x*f (x+t):ℝ)

theorem square_shift (f : ZMod p → ℝ) (h v : ZMod p) :
    ((‖raw χ f h v‖^2:ℝ):ℂ)=∑ t : ZMod p, (∑ x : ZMod p, conj (slice f t x)*slice f t (x+h))*χ.val (-(t*v)) := by
  let g (x : ZMod p) := ((f x*f (x+h):ℝ):ℂ)*χ.val (x*v)
  have eq (x : ZMod p) : (∑ y : ZMod p, g x*conj (g y))=
      ∑ t : ZMod p, (conj (slice f t x)*slice f t (x+h))*χ.val (-(t*v)) := by
    rw [←Equiv.sum_comp (Equiv.addLeft x) (fun y => g x*conj (g y))]
    apply sum_congr rfl; intro t ht; dsimp [g,slice]
    simp only [map_mul,Complex.conj_ofReal,χ.conj_neg,Complex.ofReal_mul]
    have z := congrArg χ.val (show x*v+ -((x+t)*v)= -(t*v) by ring)
    rw [χ.add] at z; rw [←z,show x+h+t=x+t+h by ring]; ring
  change ((‖∑ x, g x‖^2:ℝ):ℂ)=_
  rw [Complex.sq_norm,←Complex.mul_conj,map_sum,sum_mul]
  simp_rw [mul_sum,eq]; rw [sum_comm]; simp [sum_mul]

theorem autocorrelation (g : ZMod p → ℂ) (h : ZMod p) :
    (∑ x : ZMod p, conj (g x)*g (x+h))=(p:ℂ)*∑ z : ZMod p, ((‖hat χ g z‖^2:ℝ):ℂ)*χ.val (z*h) := by
  let c := hat χ g
  have eq (z : ZMod p) : (∑ x : ZMod p, conj (g x)*χ.val (z*x))=(p:ℂ)*conj (c z) := by
    have hp : (p:ℂ)≠0 := by exact_mod_cast NeZero.ne p
    dsimp only [c,hat]; simp only [map_mul,map_inv₀,map_natCast,map_sum,χ.conj_neg,neg_neg]
    rw [←mul_assoc,mul_inv_cancel₀ hp,one_mul]
  have expand (x : ZMod p) : g (x+h)=∑ z, c z*χ.val (z*x)*χ.val (z*h) := by
    rw [←inversion χ g (x+h)]; simp [wave,c,mul_add,χ.add,mul_assoc]
  simp_rw [expand,mul_sum]; rw [sum_comm]; apply sum_congr rfl
  intro z _
  have shape (x : ZMod p) : conj (g x)*(c z*χ.val (z*x)*χ.val (z*h))=
      (c z*χ.val (z*h))*(conj (g x)*χ.val (z*x)) := by ring
  simp_rw [shape,←mul_sum,eq]
  change _=(p:ℂ)*(((‖c z‖^2:ℝ):ℂ)*χ.val (z*h))
  rw [Complex.sq_norm,←Complex.mul_conj]; ring

theorem spectrum_identity (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) :
    ((∑ h : ZMod p, ‖raw χ f h (ξ h)‖^2:ℝ):ℂ)=
      (p:ℂ)*∑ t : ZMod p, ∑ z : ZMod p, ((‖hat χ (slice f t) z‖^2:ℝ):ℂ)*graphSum χ ξ t z := by
  rw [Complex.ofReal_sum]; simp_rw [square_shift]; simp_rw [autocorrelation χ]; rw [sum_comm,mul_sum]; apply sum_congr rfl
  intro t _; simp_rw [mul_sum,sum_mul]; rw [sum_comm]; apply sum_congr rfl
  intro z _
  unfold graphSum; simp_rw [mul_sum]
  apply sum_congr rfl; intro h _
  rw [sub_eq_add_neg,χ.add]; ring
end LTS142.FrequencyGraph
