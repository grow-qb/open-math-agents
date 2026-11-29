import SignObstruction
import CenteredMass

namespace LTS142.Rounding
open Finset Erdos142Fourier LTS142.RealPhases
theorem balanced_indicator_obstruction {p k : ℕ} [Fact p.Prime]
    (hk : 1000000000≤k) (large : 128*k^6≤p) :
    ∃ (E : Finset (ZMod p)) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p),
      0∉H ∧ |2*density E-1|≤4/(k:ℝ) ∧
      (p:ℝ)^3≤70368744177664*energy (standardCharacter p) (balanced E) H ξ ∧
      ∀ a b, ‖chirp (standardCharacter p) (fun x => (balanced E x:ℂ)) a b‖≤4/(k:ℝ) := by
  let χ := standardCharacter p
  have k0 : 0<k := by omega
  have kp : 0<(k:ℝ) := by exact_mod_cast k0
  have pp : 0<(p:ℝ) := by exact_mod_cast NeZero.pos p
  have hp : 4398046511104≤(p:ℝ) := by
    have q := Nat.pow_le_pow_left hk 6; exact_mod_cast (show 4398046511104≤p by omega)
  have mass_budget : (p:ℝ)^2≤(p:ℝ)^3/4398046511104 := by
    nlinarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg (p:ℝ))]
  have kreal : 1000000000≤(k:ℝ) := by exact_mod_cast hk
  obtain ⟨g,ξ,H,hg,en,weak⟩ := real_primes_obstruction (p:=p) k0 large
  change (p:ℝ)^3≤549755813888*energy χ g H ξ at en
  have pro := exponential_budget (P:=(p:ℝ)) (k:=(k:ℝ)) (by linarith only [kreal]) (by exact_mod_cast large)
  let L := (p:ℝ)^3/1099511627776
  obtain ⟨ω,big,tests⟩ := round_sign χ hg H ξ (e:=(1/(k:ℝ))) (L:=L) (by positivity)
    (by rw [div_le_one kp]; linarith only [kreal]) (by dsimp [L]; positivity) (by
      have v := mul_le_mul_of_nonneg_left pro (by positivity : 0≤(p:ℝ)^3)
      dsimp [L]; linarith only [en,mass_budget,v,pow_pos pp 3])
  have sBound (a b : ZMod p) : ‖chirp χ (fun x => (outcome ω x:ℂ)) a b‖≤4/(k:ℝ) := by
    have e := norm_le_insert' (chirp χ (fun x => (outcome ω x:ℂ)) a b) (chirp χ (fun x => (g x:ℂ)) a b)
    have w : ‖chirp χ (fun x => (g x:ℂ)) a b‖≤2/(k:ℝ) := (le_div_iff₀ kp).mpr (by simpa only [mul_comm] using weak a b)
    exact e.trans ((add_le_add w (tests a b)).trans_eq (by ring))
  have mean := sBound 0 0
  rw [mean_chirp,Complex.norm_real,Real.norm_eq_abs] at mean
  have m1 : |empirical ω|≤1 := mean.trans ((div_le_one kp).mpr (by linarith only [kreal]))
  refine ⟨selected ω,H.erase 0,ξ,notMem_erase _ _,mean,?_,?_⟩
  · have center := energy_center χ ω m1 (H.erase 0) ξ
    have msmall : 18*|empirical ω|^2≤1/2199023255552 := by
      have h := pow_le_pow_left₀ (abs_nonneg (empirical ω)) mean 2
      have k2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1000000000) kreal 2
      have ratio : 18*(4/(k:ℝ))^2≤1/2199023255552 := by field_simp [kp.ne']; linarith only [k2]
      linarith only [h,ratio]
    have err := mul_le_mul_of_nonneg_right msmall (by positivity : 0≤(p:ℝ)^3)
    change (p:ℝ)^3≤70368744177664*energy χ (balanced (selected ω)) (H.erase 0) ξ
    dsimp [L] at big; nlinarith only [center,big,err]
  · intro a b; have fin := center_chirp χ ω a b
    linarith only [sBound a b,mean,fin]
end LTS142.Rounding
