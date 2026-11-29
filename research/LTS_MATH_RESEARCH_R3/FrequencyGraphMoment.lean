import StandardPhase
namespace LTS142.FrequencyGraph
open Finset Erdos142Fourier
open scoped ComplexConjugate
variable {p : ℕ} [NeZero p] (χ : Character p)
abbrev P (p : ℕ) := ZMod p × ZMod p
def dom (u : P p) := u.1+u.2
def cod (ξ : ZMod p → ZMod p) (u : P p) := ξ u.1+ξ u.2
noncomputable def graphSum (ξ : ZMod p → ZMod p) (t z : ZMod p) := ∑ h, χ.val (z*h-t*ξ h)
def graphCount (ξ : ZMod p → ZMod p) :=
  (univ.filter (fun q : P p × P p => dom q.1=dom q.2 ∧ cod ξ q.1=cod ξ q.2)).card

theorem fourth_expand (ξ : ZMod p → ZMod p) (t z : ZMod p) :
    ((‖graphSum χ ξ t z‖^4:ℝ):ℂ)=∑ u : P p, ∑ v : P p,
      χ.val ((dom u-dom v)*z-(cod ξ u-cod ξ v)*t) := by
  let g := graphSum χ ξ t z
  have sq : g^2=∑ u : P p, χ.val (dom u*z-cod ξ u*t) := by
    rw [Fintype.sum_prod_type,pow_two]; dsimp [g,graphSum]; rw [sum_mul]
    apply sum_congr rfl; intro x hx; rw [mul_sum]; apply sum_congr rfl; intro y hy
    rw [←χ.add]; dsimp [dom,cod]; congr 1; ring
  have pow : ((‖g‖^4:ℝ):ℂ)=g^2*conj (g^2) := by
    rw [Complex.mul_conj,←Complex.sq_norm,norm_pow]; push_cast; ring
  change ((‖g‖^4:ℝ):ℂ)=_
  rw [pow,sq,map_sum,sum_mul]
  apply sum_congr rfl; intro u hu; rw [mul_sum]; apply sum_congr rfl; intro v hv
  rw [χ.conj_neg,←χ.add]; congr 1; ring

theorem graph_orth (a b : ZMod p) :
    (∑ t : ZMod p, ∑ z : ZMod p, χ.val (a*z-b*t))=if a=0 ∧ b=0 then (p:ℂ)^2 else 0 := by
  simp_rw [sub_eq_add_neg,←neg_mul,χ.add,←sum_mul,χ.orth,←mul_sum,χ.orth]
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [ha,hb,pow_two]

theorem graph_moment (ξ : ZMod p → ZMod p) :
    (∑ t : ZMod p,∑ z : ZMod p, ‖graphSum χ ξ t z‖^4)=(p:ℝ)^2*graphCount ξ := by
  classical
  have val : (∑ t : ZMod p, ∑ z : ZMod p, ((‖graphSum χ ξ t z‖^4:ℝ):ℂ))=(p:ℂ)^2*graphCount ξ := by
    let K (w : P p) (v : P p × P p) := χ.val ((dom v.1-dom v.2)*w.2-(cod ξ v.1-cod ξ v.2)*w.1)
    calc
      _ = ∑ w : P p, ((‖graphSum χ ξ w.1 w.2‖^4:ℝ):ℂ) := (Fintype.sum_prod_type _).symm
      _ = ∑ w : P p, ∑ v : P p × P p, K w v := by
        apply sum_congr rfl; intro w _
        rw [Fintype.sum_prod_type]; exact fourth_expand χ ξ _ _
      _ = ∑ v : P p × P p, ∑ w : P p, K w v := sum_comm
      _ = ∑ v : P p × P p, if dom v.1=dom v.2 ∧ cod ξ v.1=cod ξ v.2 then (p:ℂ)^2 else 0 := by
        apply sum_congr rfl; intro v _
        rw [Fintype.sum_prod_type]; dsimp [K]; rw [graph_orth]; simp [sub_eq_zero]
      _ = _ := by simp [graphCount,←sum_filter,mul_comm]
  exact_mod_cast val
end LTS142.FrequencyGraph
