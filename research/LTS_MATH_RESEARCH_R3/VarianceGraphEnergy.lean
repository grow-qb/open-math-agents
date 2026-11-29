import AmbiguityMass
import WeightedGraphMoment
namespace LTS142.FrequencyGraph
open Finset Erdos142Fourier
variable {p : ℕ} [NeZero p] (χ : Character p)

theorem variance_graph_bound (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) {η : ℝ} (nonnegative : 0≤η)
    (mass : (p:ℝ)^3*η≤∑ h, ‖raw χ f h (ξ h)‖^2) :
    (p:ℝ)^3*η^4≤meanSquare f^8*graphCount ξ := by
  let w := fun i : P p => weight χ f i.1 i.2
  let v := fun i : P p => ‖graphSum χ ξ i.1 i.2‖
  let s := meanSquare f
  have pos (i : P p) : 0≤w i := sq_nonneg _
  have pp : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  have s0 : 0≤s := div_nonneg (sum_nonneg (fun x _ => sq_nonneg _)) pp.le
  have total : (∑ i,w i)=(p:ℝ)*s^2 := by rw [Fintype.sum_prod_type]; exact ambiguity_total χ f
  have fourth : (∑ i,v i^4)=(p:ℝ)^2*graphCount ξ := by rw [Fintype.sum_prod_type]; exact graph_moment χ ξ
  have val:=congrArg norm (spectrum_identity χ f ξ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)),norm_mul,Complex.norm_natCast] at val
  have normle : ‖∑ i : P p, ((w i:ℝ):ℂ)*graphSum χ ξ i.1 i.2‖≤∑ i, w i*v i := by
    apply (norm_sum_le _ _).trans_eq; apply sum_congr rfl; intro i _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pos i)]
  have lower : (p:ℝ)^2*η≤∑ i,w i*v i := by
    rw [Fintype.sum_prod_type] at normle
    have est := (mass.trans_eq val).trans (mul_le_mul_of_nonneg_left normle pp.le)
    apply le_of_mul_le_mul_left (a:=(p:ℝ)) _ pp; nlinarith only [est]
  have maxw := sum_le_sum (s:=univ) (fun (i : P p) _ => mul_le_mul_of_nonneg_right (ambiguity_peak χ f i.1 i.2) (pow_nonneg (norm_nonneg (graphSum χ ξ i.1 i.2)) 4))
  change (∑ i, w i*v i^4)≤∑ i,s^2*v i^4 at maxw
  rw [←mul_sum,fourth] at maxw
  have J := weighted_power w v pos
  rw [total] at J
  have top := (pow_le_pow_left₀ (by positivity) lower 4).trans (J.trans (mul_le_mul_of_nonneg_left maxw (by positivity)))
  apply le_of_mul_le_mul_left (a:=(p:ℝ)^5) _ (by positivity)
  change (p:ℝ)^5*((p:ℝ)^3*η^4)≤(p:ℝ)^5*(s^8*graphCount ξ)
  nlinarith only [top]
end LTS142.FrequencyGraph
