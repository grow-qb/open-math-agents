import ChirpTests
import RoundingMass
import RealQuadraticObstruction
namespace LTS142.Rounding
open Finset Erdos142Fourier LTS142.RealPhases
variable {p : ℕ} [NeZero p] (χ : Character p)

theorem remove_origin {g : ZMod p → ℝ} (hg : ∀ x, |g x|≤1) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) :
    energy χ g H ξ≤energy χ g (H.erase 0) ξ+(p:ℝ)^2 := by
  by_cases hi : 0∈H
  · have z := sum_erase_add H (fun h => ‖D χ g h (ξ h)‖^2) hi
    unfold energy; rw [←z]; exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (D_bound χ hg 0 _) 2) _
  · simp [erase_eq_of_notMem hi,sq_nonneg]

theorem round_sign {g : ZMod p → ℝ} (hg : ∀ x, |g x|≤1) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p)
    {e L : ℝ} (he : 0<e) (he' : e≤1) (hL : 0≤L)
    (enough : L+(p:ℝ)^3*(4*p^2*Real.exp (-p*e^2/16))+(p:ℝ)^2<energy χ g H ξ) :
    ∃ ω : ZMod p → Bool, L<energy χ (outcome ω) (H.erase 0) ξ ∧
      ∀ a b, ‖chirp χ (fun x => (outcome ω x:ℂ)) a b-chirp χ (fun x => (g x:ℂ)) a b‖≤2*e := by
  let Q := H.erase 0
  let bad := fun ω => ∃ j : Test p, e*p≤noise g (test χ j) ω
  have probBound :=  chirp_probability χ hg he he'
  obtain ⟨ω,good,big⟩ := average_good hg bad (fun ω => energy χ (outcome ω) Q ξ) ((p:ℝ)^3) L (by positivity) hL
    (fun ω => energy_bound χ (fun x => (sign_abs (ω x)).le) Q ξ) (by
      have ev := energy_expectation χ hg Q ξ (notMem_erase _ _)
      have rem := remove_origin χ hg H ξ
      change energy χ g H ξ≤energy χ g Q ξ+_ at rem
      have small := mul_le_mul_of_nonneg_left probBound (by positivity : 0≤(p:ℝ)^3)
      change _+_*prob _ bad<_
      linarith only [enough,small,ev,rem])
  exact ⟨ω,big,fun a b => chirp_event χ good a b⟩

theorem exponential_budget {P k : ℝ} (hk : 1000000≤k) (hp : 128*k^6≤P) :
    4*P^2*Real.exp (-P*(1/k)^2/16) ≤ 1/4398046511104 := by
  have kpos : 0<k := by linarith
  have ppos : 0<P := lt_of_lt_of_le (by positivity) hp
  let x := P*(1/k)^2/16
  have hx : 0<x := by dsimp [x]; positivity
  have series := Real.pow_div_factorial_le_exp x hx.le 4
  norm_num at series
  rw [show -P*(1/k)^2/16 = -x by dsimp [x]; ring,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have k4 : (1000000:ℝ)^4≤k^4 := pow_le_pow_left₀ (by norm_num) hk 4
  have cp : 4398046511104*96*16^4*k^8 ≤ P^2 := by
    have hi := pow_le_pow_left₀ (by positivity : 0≤128*k^6) hp 2
    have hh := mul_le_mul_of_nonneg_right k4 (by positivity : 0≤k^8)
    nlinarith only [hi,hh]
  have qq : 4398046511104*4*P^2 ≤ x^4/24 := by
    dsimp [x]; field_simp [kpos.ne']; nlinarith only [cp]
  linarith only [qq,series]
end LTS142.Rounding
