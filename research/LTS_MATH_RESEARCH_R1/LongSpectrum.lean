import RunGradient
import SimultaneousComb

namespace Erdos142Ambient
open Finset Erdos142Window Erdos142Fourier Erdos142Direct Erdos142Arcs

/-- The argument K counts steps: the forbidden progression has length K+1. -/
def NoProgression (S : Finset ℕ) (K : ℕ) : Prop :=
  ∀ x d : ℕ, 0<d → ¬∀ i≤K, x+i*d∈S

theorem run_band {S : Finset ℕ} {N p q K : ℕ} (hp : p.Prime) [NeZero p]
    (hS : S⊆Icc 1 N) (hfree : NoProgression S K) (hK : 0<K) (hq : 0<q) (hscale : 100*K*q≤N)
    (hNp : 2*N<p) (U : Finset (ZMod p))
    (hU : ∀ j∈U, ‖(standardCharacter p).val ((q:ZMod p)*j)-1‖≤1/(4*(K:ℝ))) :
    (S.card:ℝ)/(16*K*p) ≤ ∑ j, ‖high U (balancedCoeff (standardCharacter p)
      (liftSet p S) (interval p N) (density S N)) j‖^2 := by
  let A := liftSet p S
  let I := interval p N
  let α := density S N
  let f := fun x => ind A x-α*ind I x
  let χ := standardCharacter p
  let c := balancedCoeff χ A I α
  have hn : 0<N := lt_of_lt_of_le (by positivity : 0<100*K*q) hscale
  have hp' : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hAc : A.card=S.card := card_lift S fun x hx => (mem_Icc.mp (hS hx)).2.trans_lt (by omega)
  have hIc : I.card=N := card_interval (by omega)
  have hAI : A⊆I := fun _ hx => (mem_lift ..).mpr (hS ((mem_lift ..).mp hx))
  have ⟨ha,hu,hd⟩ := density_facts hS hn
  have hmean : (p:ℝ)*((S.card:ℝ)/p)=S.card := by field_simp
  have hE := (coeff_bounds χ A I hAI α ((S.card:ℝ)/p) ha hu (by rwa [hIc,hAc])
    (by rwa [hAc]) (by rw [hIc]; exact_mod_cast hNp.le)).2.1
  have hfree' (x : ZMod p) (hall : ∀ i≤K, x+(i:ZMod p)*q∈A) : False := by
    have hxA : x∈A := by simpa using hall 0 (by omega)
    have hx : x.val∈S := (mem_lift S x).mp hxA
    have hxn := (mem_Icc.mp (hS hx)).2
    apply hfree x.val q hq
    intro i hi
    have hmul := Nat.mul_le_mul_right q hi
    have hscale' : K*q≤N := by
      have hh : 100*(K*q)≤N := by simpa [mul_assoc] using hscale
      omega
    have he : x+(i:ZMod p)*(q:ZMod p)=((x.val+i*q:ℕ):ZMod p) := by simp
    have hh := (mem_lift ..).mp (hall i hi)
    simpa only [he,ZMod.val_natCast_of_lt (by omega : x.val+i*q<p)] using hh
  have hgrad := run_gradient A (q:ZMod p) K hfree'
  have hbase := interval_shift_energy (p:=p) (N:=N) (q:=q) hp.one_lt (by omega)
  have hpt (x : ZMod p) : (ind A (x+q)-ind A x)^2 ≤
      2*(f (x+q)-f x)^2 + 2*α^2*(ind I (x+q)-ind I x)^2 := by
    dsimp only [f]
    nlinarith only [sq_nonneg (ind A (x+q)-ind A x-2*α*(ind I (x+q)-ind I x))]
  have hsum := sum_le_sum (s:=univ) fun x _ => hpt x
  simp only [sum_add_distrib,← mul_sum] at hsum
  change (∑ x, (ind I (x+q)-ind I x)^2)≤4*(q:ℝ) at hbase
  have hbasem := mul_le_mul_of_nonneg_left hbase (show 0≤2*α^2 by positivity)
  have hscale' : 100*(K:ℝ)*q≤N := by exact_mod_cast hscale
  have hscale₂ := mul_le_mul_of_nonneg_right hscale' (sq_nonneg α)
  have hα₂ : α^2≤α := by nlinarith only [mul_nonneg ha (sub_nonneg.mpr hu)]
  have he₂ := mul_le_mul_of_nonneg_left hα₂ (Nat.cast_nonneg (α:=ℝ) N)
  have hKr : 0<(K:ℝ) := by exact_mod_cast hK
  have hK₁ : (1:ℝ)≤K := by exact_mod_cast hK
  let Df := ∑ x, (f (x+q)-f x)^2
  have hdiff : (S.card:ℝ) ≤ 2*(K:ℝ)*Df := by
    rw [hAc] at hgrad
    change (N:ℝ)*α=S.card at hd
    have hm := mul_le_mul_of_nonneg_left hsum hKr.le
    have hbm := mul_le_mul_of_nonneg_left hbasem hKr.le
    dsimp only [Df]
    nlinarith only [hgrad,hm,hbm,hscale₂,he₂,hd,Nat.cast_nonneg (α:=ℝ) S.card]
  let tailEnergy := ∑ j, ‖high U c j‖^2
  let totalEnergy := ∑ j, ‖c j‖^2
  have hup := gradient_upper_at χ f (q:ZMod p) U (1/(4*(K:ℝ))) hU
  change Df ≤ (p:ℝ)*((1/(4*(K:ℝ)))^2*totalEnergy+4*tailEnergy) at hup
  have henergy := mul_le_mul_of_nonneg_left hE hp'.le
  change (p:ℝ)*totalEnergy≤_ at henergy
  rw [hmean] at henergy
  have hsmall : 2*(K:ℝ)*(p*((1/(4*(K:ℝ)))^2*totalEnergy))≤(S.card:ℝ)/8 := by
    field_simp
    have hz := mul_le_mul_of_nonneg_right hK₁ (Nat.cast_nonneg (α:=ℝ) S.card)
    nlinarith only [henergy,hz]
  have hz := mul_le_mul_of_nonneg_left hup (show 0≤2*(K:ℝ) by positivity)
  apply (div_le_iff₀ (by positivity)).mpr
  change (S.card:ℝ) ≤ tailEnergy*(16*K*p)
  have he : 2*(K:ℝ)*(p*((1/(4*(K:ℝ)))^2*totalEnergy+4*tailEnergy)) =
      2*(K:ℝ)*(p*((1/(4*(K:ℝ)))^2*totalEnergy))+8*K*p*tailEnergy := by ring
  rw [he] at hz
  linarith only [hdiff,hz,hsmall,Nat.cast_nonneg (α:=ℝ) S.card]

/-- For a set free of (K+1)-term progressions, any prescribed list of
frequencies of the indicated size misses a definite amount of energy. -/
theorem beyond_any_length {S : Finset ℕ} {N p K : ℕ} (hp : p.Prime) [NeZero p]
    (hS : S⊆Icc 1 N) (hfree : NoProgression S K) (hK : 0<K)
    (hNp : 2*N<p) (F : Finset (ZMod p)) (hsize : 100*K*(64*K)^F.card≤N) :
    (S.card:ℝ)/(16*K*p) ≤ ∑ j, ‖high F (balancedCoeff (standardCharacter p)
      (liftSet p S) (interval p N) (density S N)) j‖^2 := by
  obtain ⟨q,hq,hql,hF⟩ := fit_box (64*K) (by positivity) F
  have hscale := (Nat.mul_le_mul_left (100*K) hql).trans hsize
  apply run_band hp hS hfree hK hq hscale hNp F
  intro j hj
  have hbig : 8≤p := by
    have ht := Nat.mul_le_mul (show 1≤K from hK) (show 1≤q from hq)
    have hr : 100*(K*q)≤N := by simpa [mul_assoc] using hscale
    omega
  have hh := ball_variation (standardCharacter p) (hF j hj)
  apply hh.trans
  apply (mul_le_mul_of_nonneg_left (generator_bound hbig) (Nat.cast_nonneg (p/(64*K)))).trans
  have hdiv : ((p/(64*K):ℕ):ℝ)*(64*(K:ℝ))≤p := by exact_mod_cast Nat.div_mul_le_self p (64*K)
  have hp' : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hk' : (0:ℝ)<K := by exact_mod_cast hK
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hp' (by positivity)).mpr
  nlinarith only [hdiv]

end Erdos142Ambient
