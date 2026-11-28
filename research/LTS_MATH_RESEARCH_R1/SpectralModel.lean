import WindowAverage
import FourierSplit

namespace Erdos142Fourier
open Finset Erdos142Direct
variable {p : ℕ} [NeZero p] (χ : Character p)

noncomputable def balancedCoeff (A I : Finset (ZMod p)) (α : ℝ) :=
  hat χ fun x => ((ind A x-α*ind I x:ℝ):ℂ)

noncomputable def occCoeff (A : Finset (ZMod p)) := hat χ fun x => (ind A x:ℂ)

theorem coeff_bounds (A I : Finset (ZMod p)) (hAI : A⊆I) (α δ : ℝ)
    (hα : 0≤α) (hu : α≤1) (hd : (I.card:ℝ)*α=A.card)
    (hδ : (p:ℝ)*δ=A.card) (hsize : 2*(I.card:ℝ)≤p) :
    (∀ j, ‖balancedCoeff χ A I α j‖≤α) ∧
    (∑ j, ‖balancedCoeff χ A I α j‖^2)≤δ ∧ (∑ j, ‖occCoeff χ A j‖^2)≤δ := by
  have h₀ : (0:ℝ)<p := by exact_mod_cast (NeZero.pos p)
  have hc : 0≤(A.card:ℝ) := by positivity
  have ⟨hl₁,hl₂⟩ := balanced_masses A I hAI α hα hu hd
  have h := mul_le_mul_of_nonneg_right hsize hα
  constructor
  · intro j
    apply (hat_l1 χ _ j).trans
    simp only [Complex.norm_real,Real.norm_eq_abs,hl₁]
    apply (div_le_iff₀ h₀).mpr
    nlinarith only [h,hd,mul_nonneg hα hc]
  constructor
  · have hP := parseval χ (fun x => ((ind A x-α*ind I x:ℝ):ℂ))
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,hl₂] at hP
    apply le_of_mul_le_mul_left (a := (p:ℝ)) _ h₀
    change (p:ℝ)*(∑ j, ‖hat χ _ j‖^2) ≤ _
    rw [← hP,hδ]
    nlinarith only [mul_nonneg hα hc]
  · have hP := parseval χ (fun x => (ind A x:ℂ))
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,indicator_energy] at hP
    apply le_of_mul_le_mul_left (a := (p:ℝ)) _ h₀
    exact hP.symm.le.trans hδ.symm.le

theorem split_model_ident (A I U : Finset (ZMod p)) (α : ℝ)
    (hU : ∀ j, -j∈U ↔ j∈U) (x : ZMod p) :
    let c := balancedCoeff χ A I α
    let h := high U c
    let M := α*ind I x + (wave χ (low U c) x).re
    ((ind A x-M:ℝ):ℂ) = wave χ h x ∧
    wave χ (fun j => occCoeff χ A j-h j) x = (M:ℂ) := by
  dsimp only
  have hL := real_low χ U hU (fun t => ind A t-α*ind I t) x
  have hsum := split_wave χ U (fun t => ((ind A t-α*ind I t:ℝ):ℂ)) x
  change ((wave χ (low U (balancedCoeff χ A I α)) x).re:ℂ) = _ at hL
  change wave χ (low U (balancedCoeff χ A I α)) x + wave χ (high U (balancedCoeff χ A I α)) x = _ at hsum
  have he : ((ind A x-(α*ind I x+(wave χ (low U (balancedCoeff χ A I α)) x).re):ℝ):ℂ) =
      wave χ (high U (balancedCoeff χ A I α)) x := by
    push_cast at hsum ⊢
    rw [hL]
    calc
      _ = ((ind A x:ℂ)-(α:ℂ)*(ind I x:ℂ))-wave χ (low U (balancedCoeff χ A I α)) x := by unfold balancedCoeff; ring
      _ = _ := by rw [← hsum]; ring
  refine ⟨he,?_⟩
  rw [wave_sub,occCoeff,inversion,← he]
  push_cast
  ring

end Erdos142Fourier
