import GradientComb
import DensityConsequences

namespace Erdos142Ambient
open Finset Erdos142Window Erdos142Fourier Erdos142Direct Erdos142Arcs

/-- A positive fraction of the balanced Fourier energy is forced outside
any band on which the q-translation multiplier varies by at most 1/4. -/
theorem four_free_band {S : Finset ℕ} {N p q : ℕ} (hp : p.Prime) [NeZero p]
    (hS : S⊆Icc 1 N) (h4 : FourFree S) (hq : 0<q) (hscale : 100*q≤N)
    (hNp : 2*N<p) (U : Finset (ZMod p))
    (hU : ∀ j∈U, ‖(standardCharacter p).val ((q:ZMod p)*j)-1‖≤1/4) :
    (S.card:ℝ)/(32*p) ≤ ∑ j, ‖high U (balancedCoeff (standardCharacter p)
      (liftSet p S) (interval p N) (density S N)) j‖^2 := by
  let A := liftSet p S
  let I := interval p N
  let α := density S N
  let f := fun x => ind A x-α*ind I x
  let χ := standardCharacter p
  let c := balancedCoeff χ A I α
  have hn : 0<N := by omega
  have hp' : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hAc : A.card=S.card := card_lift S fun x hx => (mem_Icc.mp (hS hx)).2.trans_lt (by omega)
  have hIc : I.card=N := card_interval (by omega)
  have hAI : A⊆I := fun _ hx => (mem_lift ..).mpr (hS ((mem_lift ..).mp hx))
  have ⟨ha,hu,hd⟩ := density_facts hS hn
  have hmean : (p:ℝ)*((S.card:ℝ)/p)=S.card := by field_simp
  have hE := (coeff_bounds χ A I hAI α ((S.card:ℝ)/p) ha hu (by rwa [hIc,hAc])
    (by rwa [hAc]) (by rw [hIc]; exact_mod_cast hNp.le)).2.1
  have h4' (x : ZMod p) (hx : x∈A) (hy : x+q∈A) (hz : x+2*q∈A) (hw : x+3*q∈A) : False := by
    have h₁ : x.val∈S := (mem_lift ..).mp hx
    have hxn := (mem_Icc.mp (hS h₁)).2
    have he (n : ℕ) (ht : n≤3) : (x+(n:ZMod p)*(q:ZMod p)).val=x.val+n*q := by
      have hnom : n*q≤3*q := Nat.mul_le_mul_right _ ht
      have heq : x+(n:ZMod p)*(q:ZMod p)=((x.val+n*q:ℕ):ZMod p) := by simp
      rw [heq,ZMod.val_natCast_of_lt (by omega)]
    have hh (n : ℕ) (ht : n≤3) (h : x+(n:ZMod p)*(q:ZMod p)∈A) : x.val+n*q∈S :=
      he n ht ▸ (mem_lift ..).mp h
    exact h4 x.val q hq h₁ (by simpa using hh 1 (by decide) (by simpa using hy))
      (hh 2 (by decide) hz) (hh 3 (by decide) hw)
  have hgrad := four_run_gradient A (q:ZMod p) h4'
  have hbase := interval_shift_energy (p:=p) (N:=N) (q:=q) hp.one_lt (by omega)
  have hpt (x : ZMod p) : (ind A (x+q)-ind A x)^2 ≤
      2*(f (x+q)-f x)^2 + 2*α^2*(ind I (x+q)-ind I x)^2 := by
    dsimp only [f]
    nlinarith only [sq_nonneg (ind A (x+q)-ind A x-2*α*(ind I (x+q)-ind I x))]
  have hsum := sum_le_sum (s:=univ) fun x _ => hpt x
  simp only [sum_add_distrib,← mul_sum] at hsum
  change (∑ x, (ind I (x+q)-ind I x)^2)≤4*(q:ℝ) at hbase
  have hbasem := mul_le_mul_of_nonneg_left hbase (show 0≤2*α^2 by positivity)
  have hscale' : 100*(q:ℝ)≤N := by exact_mod_cast hscale
  have hscale₂ := mul_le_mul_of_nonneg_right hscale' (sq_nonneg α)
  have hα₂ : α^2≤α := by nlinarith only [mul_nonneg ha (sub_nonneg.mpr hu)]
  have he₂ := mul_le_mul_of_nonneg_left hα₂ (Nat.cast_nonneg (α:=ℝ) N)
  have hdiff : (S.card:ℝ)/4 ≤ ∑ x, (f (x+q)-f x)^2 := by
    rw [hAc] at hgrad
    change (N:ℝ)*α=S.card at hd
    nlinarith only [hgrad,hsum,hbasem,hscale₂,he₂,hd,Nat.cast_nonneg (α:=ℝ) S.card]
  have hup := gradient_upper χ f (q:ZMod p) U hU
  change (∑ x, (f (x+q)-f x)^2) ≤ (p:ℝ)*((1/16)*∑ j, ‖c j‖^2+4*∑ j, ‖high U c j‖^2) at hup
  have henergy := mul_le_mul_of_nonneg_left hE hp'.le
  change (p:ℝ)*(∑ j, ‖c j‖^2)≤_ at henergy
  rw [hmean] at henergy
  apply (div_le_iff₀ (by positivity)).mpr
  change (S.card:ℝ) ≤ (∑ j, ‖high U c j‖^2)*(32*p)
  nlinarith only [hdiff,hup,henergy,Nat.cast_nonneg (α:=ℝ) S.card]

def phaseComb (p q : ℕ) [NeZero p] : Finset (ZMod p) :=
  univ.filter fun j => (q:ZMod p)*j∈ball (p/64)

theorem four_free_comb {S : Finset ℕ} {N p q : ℕ} (hp : p.Prime) [NeZero p]
    (hS : S⊆Icc 1 N) (h4 : FourFree S) (hq : 0<q) (hscale : 100*q≤N) (hNp : 2*N<p) :
    (S.card:ℝ)/(32*p) ≤ ∑ j, ‖high (phaseComb p q) (balancedCoeff (standardCharacter p)
      (liftSet p S) (interval p N) (density S N)) j‖^2 := by
  apply four_free_band hp hS h4 hq hscale hNp
  intro j hj
  have hh := ball_variation (standardCharacter p) (mem_filter.mp hj).2
  have hg := generator_bound (p:=p) (by omega)
  apply hh.trans
  apply (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (p/64))).trans
  have hrem : ((p/64:ℕ):ℝ)*64≤p := by exact_mod_cast Nat.div_mul_le_self p 64
  have hp' : (0:ℝ)<p := by exact_mod_cast hp.pos
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hp').mpr; linarith

/-- Outside the original union of arcs, with only Q D⁴ length loss.
The conclusion controls total energy rather than a cubic-scale coefficient. -/
theorem four_free_minor_energy {S : Finset ℕ} {N D p : ℕ} (hp : p.Prime) [NeZero p]
    (hS : S⊆Icc 1 N) (h4 : FourFree S) (hD : 2≤D) (hsize : 100*stride D*D^4≤N)
    (hNp : 2*N<p) :
    (S.card:ℝ)/(32*p) ≤ ∑ j, ‖high (modes D (N/D^4)) (balancedCoeff (standardCharacter p)
      (liftSet p S) (interval p N) (density S N)) j‖^2 := by
  have hQ := stride_pos D
  have hd : 0<D^4 := by positivity
  have hscale : 100*stride D ≤ N := (Nat.le_mul_of_pos_right _ hd).trans hsize
  have hm : 100*stride D ≤ N/D^4 := (Nat.le_div_iff_mul_le hd).mpr hsize
  apply four_free_band hp hS h4 hQ hscale hNp
  intro j hj
  have hpos : 0<N/D^4 := by omega
  have ht := major_generator (standardCharacter p) hpos (fun _ h₁ h₂ => dvd_stride h₁ h₂)
    (generator_bound (by omega)) hj
  apply ht.trans
  have hm' : 100*(stride D:ℝ) ≤ ((N/D^4:ℕ):ℝ) := by exact_mod_cast hm
  apply (div_le_iff₀ (by exact_mod_cast hpos)).mpr
  linarith

end Erdos142Ambient
