import AmbientAlternative
import ArcGeometry

namespace Erdos142Ambient
open Finset Erdos142Fourier Erdos142Direct Erdos142Window Erdos142Arcs
variable {p : ℕ} [NeZero p]

theorem signed_phase (j x : ZMod p) :
    (standardCharacter p).val (-(j*x)) =
      Complex.exp (-(2*Real.pi*Complex.I*(j.val:ℂ)*(x.val:ℂ)/(p:ℂ))) := by
  have h : canonical (j*x)=Complex.exp (2*Real.pi*Complex.I*j.val*x.val/(p:ℂ)) := by
    rw [canonical,ZMod.val_mul,eNat_mod,eNat,Nat.cast_mul]
    congr 1; ring
  have hprod : canonical (j*x)*canonical (-(j*x))=1 := by rw [← canonical_add]; simp [canonical_zero]
  change canonical (-(j*x))=_
  apply mul_left_cancel₀ (a:=canonical (j*x)) (by simp [canonical,eNat,Complex.exp_ne_zero])
  rw [hprod,h,← Complex.exp_add,add_neg_cancel,Complex.exp_zero]

noncomputable def intervalFourier (S : Finset ℕ) (N : ℕ) (α : ℝ) (j : ZMod p) : ℂ :=
  (p:ℂ)⁻¹ * ∑ x : ZMod p,
    (((if x.val∈S then (1:ℝ) else 0)-α*(if 1≤x.val ∧ x.val≤N then (1:ℝ) else 0):ℝ):ℂ) *
      Complex.exp (-(2*Real.pi*Complex.I*j.val*x.val/(p:ℂ)))

theorem intervalFourier_eq (S : Finset ℕ) (N : ℕ) (α : ℝ) (j : ZMod p) :
    intervalFourier S N α j = balancedCoeff (standardCharacter p) (liftSet p S) (interval p N) α j := by
  simp [intervalFourier,balancedCoeff,hat,ind,interval,mem_lift,signed_phase]

theorem witness_iff_explicit {N D p : ℕ} (S : Finset ℕ) (hp : p.Prime) (hm : 0<N/D^4)
    (α s : ℝ) :
    witness S N D p hp α s ↔
    letI : NeZero p := ⟨hp.ne_zero⟩
    ∃ j : ZMod p, (∀ d : ℕ, 1≤d → d≤D → ∀ k : ℤ,
      1/(2*(N/D^4:ℕ)) < |(d:ℝ)*j.val/p-k|) ∧ s≤‖intervalFourier S N α j‖ := by
  let : NeZero p := ⟨hp.ne_zero⟩
  simp only [witness,intervalFourier_eq,outside_iff_distance _ _ hm]

end Erdos142Ambient
