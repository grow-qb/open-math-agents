import SpectralModel
import AmbientAlternative

namespace Erdos142Fourier
open Finset Erdos142Direct
variable {p : ℕ} [NeZero p]

/-- Elementary uncertainty bound, independent of progressions. It
identifies an automatic regime of the Fourier-tail conclusions. -/
theorem balanced_uncertainty (χ : Character p) (A I U : Finset (ZMod p)) (hAI : A⊆I)
    (α : ℝ) (ha : 0≤α) (hu : α≤1) (hd : (I.card:ℝ)*α=A.card) :
    let c := balancedCoeff χ A I α
    let V := (1-α)*A.card
    (p:ℝ)*V ≤ (p:ℝ)^2*∑ j, ‖high U c j‖^2 + 4*U.card*V^2 := by
  let V := (1-α)*A.card
  let c := balancedCoeff χ A I α
  have hp : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  obtain ⟨hl,he⟩ := balanced_masses A I hAI α ha hu hd
  have htot := parseval χ (fun x => ((ind A x-α*ind I x:ℝ):ℂ))
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,he] at htot
  change V=p*∑ j, ‖c j‖^2 at htot
  have hpt (j : ZMod p) : (p:ℝ)^2*‖c j‖^2 ≤ (p:ℝ)^2*‖high U c j‖^2 + (if j∈U then 4*V^2 else 0) := by
    by_cases hj : j∈U
    · have hh := hat_l1 χ (fun x => ((ind A x-α*ind I x:ℝ):ℂ)) j
      simp only [Complex.norm_real,Real.norm_eq_abs,hl] at hh
      change ‖c j‖≤2*(1-α)*A.card/p at hh
      have hm := (le_div_iff₀ hp).mp hh
      have hsq : (‖c j‖*p)^2 ≤ (2*((1-α)*A.card))^2 := by
        apply pow_le_pow_left₀ (by positivity) _
        linarith only [hm]
      simp only [high,if_pos hj,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,mul_zero,zero_add]
      dsimp only [V]
      nlinarith only [hsq]
    · simp [high,hj]
  have hh := sum_le_sum (s:=univ) fun j _ => hpt j
  simp only [sum_add_distrib,← mul_sum,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul] at hh
  change (p:ℝ)*V ≤ p^2*∑ j, ‖high U c j‖^2 + 4*U.card*V^2
  have hscale := congrArg (fun z:ℝ => (p:ℝ)*z) htot
  nlinarith only [hh,hscale]

theorem half_energy_without_freeness (χ : Character p) (A I U : Finset (ZMod p)) (hAI : A⊆I)
    (α : ℝ) (ha : 0≤α) (hu : α≤1) (hd : (I.card:ℝ)*α=A.card)
    (hbudget : 8*U.card*((1-α)*A.card)≤(p:ℝ)) :
    (1-α)*A.card/(2*p) ≤ ∑ j, ‖high U (balancedCoeff χ A I α) j‖^2 := by
  have h := balanced_uncertainty χ A I U hAI α ha hu hd
  have hp : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  have hv : 0≤(1-α)*A.card := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hb := mul_le_mul_of_nonneg_right hbudget hv
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left (a:=(p:ℝ)) _ hp
  dsimp only at h
  nlinarith only [h,hb]

end Erdos142Fourier
