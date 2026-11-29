import ChirpTests
import RoundingMass
namespace LTS142.Rounding
open Finset Erdos142Fourier LTS142.RealPhases
variable {p : ℕ} [NeZero p] (χ : Character p)

def selected (ω : ZMod p → Bool) := (univ : Finset (ZMod p)).filter fun x => ω x=true
noncomputable def density (E : Finset (ZMod p)) : ℝ := E.card/(p:ℝ)
noncomputable def balanced (E : Finset (ZMod p)) (x : ZMod p) : ℝ := (if x∈E then 1 else 0)-density E
noncomputable def empirical (ω : ZMod p → Bool) := 2*density (selected ω)-1

theorem center_point (ω : ZMod p → Bool) (x : ZMod p) :
    2*balanced (selected ω) x=outcome ω x-empirical ω := by
  unfold balanced empirical; by_cases h : ω x=true <;> simp [selected,h,outcome,sign] <;> ring

theorem mean_identity (ω : ZMod p → Bool) : (∑ x, outcome ω x)=(p:ℝ)*empirical ω := by
  have row (x : ZMod p) : outcome ω x=2*(if x∈selected ω then (1:ℝ) else 0)-1 := by
    by_cases h : ω x=true <;> norm_num [selected,h,outcome,sign]
  simp_rw [row,sum_sub_distrib,←mul_sum]
  have hp : (p:ℝ)≠0 := by exact_mod_cast NeZero.ne p
  simp [empirical,density,mul_sub]; field_simp [hp]

theorem mean_chirp (ω : ZMod p → Bool) :
    chirp χ (fun x => (outcome ω x:ℂ)) 0 0=(empirical ω:ℂ) := by
  rw [chirp_sum]; simp only [neg_zero,zero_mul,sub_zero,χ.zero,mul_one]
  rw [←Complex.ofReal_sum,mean_identity]; push_cast
  field_simp [show (p:ℂ)≠0 by exact_mod_cast NeZero.ne p]

theorem raw_one (a b : ZMod p) : ‖raw χ (fun _ => 1) a b‖≤p := by
  apply (norm_sum_le _ _).trans
  simp [phase,χ.norm_one]

theorem center_raw (ω : ZMod p → Bool) (a b : ZMod p) :
    2*raw χ (balanced (selected ω)) a b=raw χ (outcome ω) a b-(empirical ω:ℂ)*raw χ (fun _ => 1) a b := by
  simp only [raw,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl; intro x _; push_cast
  have h : (2:ℂ)*(balanced (selected ω) x:ℂ)=(outcome ω x:ℂ)-(empirical ω:ℂ) := by exact_mod_cast center_point ω x
  linear_combination phase χ a b x*h

theorem center_chirp (ω : ZMod p → Bool) (a b : ZMod p) :
    2*‖chirp χ (fun x => (balanced (selected ω) x:ℂ)) a b‖≤
      ‖chirp χ (fun x => (outcome ω x:ℂ)) a b‖+|empirical ω| := by
  have h := congrArg norm (center_raw χ ω a b)
  rw [norm_mul,Complex.norm_ofNat] at h
  have upper := norm_sub_le (raw χ (outcome ω) a b) ((empirical ω:ℂ)*raw χ (fun _ => 1) a b)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at upper
  have h' := (le_of_eq h).trans (upper.trans (add_le_add_right (mul_le_mul_of_nonneg_left (raw_one χ a b) (abs_nonneg _)) _))
  simp only [raw_chirp,norm_mul,Complex.norm_natCast] at h'
  apply le_of_mul_le_mul_left (a:=(p:ℝ)) _ (by exact_mod_cast NeZero.pos p)
  linarith only [show (p:ℝ)*(2*‖chirp χ (fun x => (balanced (selected ω) x:ℂ)) a b‖) ≤
      (p:ℝ)*(‖chirp χ (fun x => (outcome ω x:ℂ)) a b‖+|empirical ω|) by nlinarith only [h']]
end LTS142.Rounding
