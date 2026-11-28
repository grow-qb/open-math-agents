import SpectralChange
import SpectralModel
import ModelCloseness
import DirectConstants

namespace Erdos142Window
open Finset Erdos142Fourier Erdos142Direct Erdos142Arcs
variable {p m : ℕ} [NeZero p]

noncomputable def realFrames (v : Fin m → ZMod p) (a : ZMod p → ℝ) :=
  ∑ i, ∑ j, ∑ x, a x*a (x+(v i-v j))*a (x+2*(v i-v j))

theorem realFrames_cast (v : Fin m → ZMod p) (a : ZMod p → ℝ) :
    (realFrames v a:ℂ) = pairCount v (fun x => (a x:ℂ)) (fun x => (a x:ℂ)) (fun x => (a x:ℂ)) := by
  simp [realFrames,pairCount]

theorem model_change (χ : Character p) (v : Fin m → ZMod p) (hv : Function.Injective v)
    (h₂ : IsUnit (2:ZMod p)) (A I U : Finset (ZMod p)) (hU : ∀ j, -j∈U ↔ j∈U)
    (α δ s : ℝ) (hs : 0≤s)
    (hc : ∀ j, ‖high U (balancedCoeff χ A I α) j‖≤s)
    (Ef : ∑ j, ‖balancedCoeff χ A I α j‖^2 ≤ δ)
    (Ea : ∑ j, ‖occCoeff χ A j‖^2 ≤ δ) :
    realFrames v (smoothModel χ I α (low U (balancedCoeff χ A I α))) -
      realFrames v (ind A) ≤ m*(p:ℝ)^2*(7*s*δ) := by
  let h := high U (balancedCoeff χ A I α)
  let b := fun j => occCoeff χ A j-h j
  let M := smoothModel χ I α (low U (balancedCoeff χ A I α))
  have hE := model_energy (occCoeff χ A) h δ Ea ((high_energy ..).trans Ef)
  have hsm (i) : ‖occCoeff χ A i-b i‖ ≤ s := by simpa [b,h] using hc i
  have hb (x) : wave χ b x = (M x:ℂ) := (split_model_ident χ A I U α hU x).2
  have ha (x) : wave χ (occCoeff χ A) x = (ind A x:ℂ) := inversion χ _ x
  have he := pair_change χ v hv h₂ (occCoeff χ A) b s δ hs hsm Ea hE
  simp_rw [funext ha,funext hb,← realFrames_cast] at he
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Fintype.card_fin] at he
  have hl := (abs_le.mp he).1
  change realFrames v M-realFrames v (ind A) ≤ _
  linarith only [hl]

theorem divide_frame_budgets {N p m L α δ s T A M : ℝ}
    (hN : 0<N) (hp : 2*N≤p ∧ p≤4*N) (hm : 0<m) (hL : 0<L)
    (hα : 0≤α) (hδ : 0≤δ) (hden : α≤4*δ)
    (hsize : 10^13*L≤α^2*N) (hwin : N≤(2*10^9)*L*m)
    (hmodel : m^2*(p*δ^3/10)≤M) (herror : M-A≤m*p^2*(7*s*δ))
    (hdiag : A≤m*(T+δ*p)) (hsmall : s≤α^2/(10^14*L)) :
    α^3*N^2/(10^12*L)≤T := by
  apply quantitative_count_of_small (s := s) (A := A/m) (M := M/m) hN hp hm.le hL hα hδ hden hsize hwin
  · apply (le_div_iff₀ hm).mpr; nlinarith only [hmodel]
  · rw [← sub_div]; apply (div_le_iff₀ hm).mpr; nlinarith only [herror]
  · apply (div_le_iff₀ hm).mpr; nlinarith only [hdiag]
  · exact hsmall

end Erdos142Window
