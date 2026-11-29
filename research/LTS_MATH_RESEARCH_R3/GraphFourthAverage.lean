import FrequencyGraphMoment
namespace LTS142.FrequencyGraph
open Finset Erdos142Fourier
variable {p : ℕ} [NeZero p] (χ : Character p)

theorem fourth_sum (v : ZMod p → ℝ) : (∑ t, v t)^4≤(p:ℝ)^3*∑ t, (v t)^4 := by
  have first := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod p)) (fun _ => (1:ℝ)) v
  have next := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod p)) (fun _ => (1:ℝ)) (fun t => (v t)^2)
  simp only [one_mul,one_pow,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] at first next
  have sq := pow_le_pow_left₀ (sq_nonneg _) first 2
  have sc := mul_le_mul_of_nonneg_left next (sq_nonneg (p:ℝ))
  simp_rw [←pow_mul] at sc; norm_num at sc
  nlinarith only [sq,sc]

theorem conclude_energy (ξ sel : ZMod p → ZMod p) {η : ℝ} (pos : 0≤η)
    (le : (p:ℝ)^2*η≤∑ t, ‖graphSum χ ξ t (sel t)‖) :
    (p:ℝ)^3*η^4≤graphCount ξ := by
  let v := fun t => ‖graphSum χ ξ t (sel t)‖
  have all := sum_le_sum (s:=univ) (fun t _ => single_le_sum (s:=univ)
    (f:=fun z => ‖graphSum χ ξ t z‖^4) (fun z _ => by positivity) (mem_univ (sel t)))
  rw [graph_moment] at all
  have ppos : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  have e := (pow_le_pow_left₀ (by positivity) le 4).trans (fourth_sum v)
  have L := e.trans (mul_le_mul_of_nonneg_left all (by positivity))
  apply le_of_mul_le_mul_left (a:=(p:ℝ)^5) _ (by positivity)
  nlinarith only [L]
end LTS142.FrequencyGraph
