import RothConsequence
import StrideGrowth
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.NumberTheory.Bertrand

namespace Erdos142Ambient
open Finset Real Erdos142Window

/-- A uniform scale budget for all integer cutoffs up to log(N)/100.
Logarithms are natural. -/
theorem logarithmic_budget {N D : ℕ} (hlog : 256≤log (N:ℝ))
    (hD : (D:ℝ)≤log (N:ℝ)/100) :
    4*(10^13)*(loss D:ℝ) ≤ exp (log (N:ℝ)/2) := by
  have hbase : (2:ℝ)≤exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hpow : (loss D:ℝ) ≤ (2:ℝ)^(13*D) := by exact_mod_cast stride_loss_le_pow D
  have hp : (2:ℝ)^(13*D) ≤ exp (13*(D:ℝ)) := by
    calc
      _ ≤ (exp 1)^(13*D) := by gcongr
      _ = _ := by rw [← exp_nat_mul]; push_cast; ring_nf
  have hconst : (4:ℝ)*10^13 ≤ exp 46 := by
    calc
      _ ≤ (2:ℝ)^46 := by norm_num
      _ ≤ (exp 1)^46 := by gcongr
      _ = _ := by rw [← exp_nat_mul]; norm_num
  calc
    _ ≤ exp 46 * exp (13*(D:ℝ)) := mul_le_mul hconst (hpow.trans hp) (by positivity) (exp_pos _).le
    _ = exp (46+13*(D:ℝ)) := (exp_add ..).symm
    _ ≤ _ := exp_le_exp.mpr (by linarith only [hlog,hD])

/-- Behrend's lower bound makes the finite scale hypothesis automatic for
every half-maximizer and every cutoff D≤log N/100 at log N≥256. -/
theorem half_max_size {S : Finset ℕ} {N D : ℕ}
    (hn : 0<N) (hlog : 256≤log (N:ℝ)) (hD : (D:ℝ)≤log (N:ℝ)/100)
    (hhalf : rothNumberNat N≤2*S.card) :
    10^13*(loss D:ℝ) ≤ (density S N)^2*N := by
  have hN : (0:ℝ)<N := by exact_mod_cast hn
  have hb := Behrend.roth_lower_bound (N:=N)
  have hh : (rothNumberNat N:ℝ) ≤ 2*(S.card:ℝ) := by exact_mod_cast hhalf
  have hα : 0≤density S N := by unfold density; positivity
  have hd : (N:ℝ)*density S N = S.card := by unfold density; field_simp
  have he : exp (-4*√(log (N:ℝ))) ≤ 2*density S N := by
    apply le_of_mul_le_mul_left (a:=(N:ℝ)) _ hN
    nlinarith only [hb,hh,hd]
  have hsq : (exp (-4*√(log (N:ℝ))))^2 ≤ (2*density S N)^2 := by gcongr
  have hu := Real.sq_sqrt (show 0≤log (N:ℝ) by linarith)
  have hv : 16 ≤ √(log (N:ℝ)) := by
    by_contra! h
    have hsq' := mul_pos (by linarith : 0<16-√(log (N:ℝ))) (show 0<16+√(log (N:ℝ)) by positivity)
    nlinarith only [hsq',hu,hlog]
  have hw := mul_nonneg (sub_nonneg.mpr hv) (sqrt_nonneg (log (N:ℝ)))
  have hc : exp (log (N:ℝ)/2) ≤ (exp (-4*√(log (N:ℝ))))^2*N := by
    calc
      _ ≤ exp (2*(-4*√(log (N:ℝ)))+log (N:ℝ)) := exp_le_exp.mpr (by nlinarith only [hu,hw])
      _ = _ := by rw [exp_add, exp_log hN, two_mul, exp_add, pow_two]
  have hz := mul_le_mul_of_nonneg_right hsq hN.le
  nlinarith only [logarithmic_budget hlog hD,hc,hz]

theorem half_max_spectrum {S : Finset ℕ} {N D : ℕ} (hS : S⊆Icc 1 N)
    (hfree : ThreeAPFree (S:Set ℕ)) (hn : 0<N) (hlog : 256≤log (N:ℝ))
    (hd : 2≤D) (hD : (D:ℝ)≤log (N:ℝ)/100) (hhalf : rothNumberNat N≤2*S.card) :
    ∀ p (hp : p.Prime), 2*N<p → p<4*N →
      witness S N D p hp (density S N) ((density S N)^2/(10^14*(loss D:ℝ))) :=
  three_free_spectrum hS hfree hd (half_max_size hn hlog hD hhalf)

/-- The interval of primes in the conclusion is nonempty. -/
theorem ambient_prime {N : ℕ} (hn : 0<N) : ∃ p : ℕ, p.Prime ∧ 2*N<p ∧ p<4*N := by
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (2*N) (by omega)
  have hn₄ : ¬ (4*N).Prime := by
    intro he
    have hd : 2∣4*N := by exact ⟨2*N,by ring⟩
    rcases (Nat.dvd_prime he).mp hd with h|h <;> omega
  refine ⟨p,hp,h₁,?_⟩
  by_contra! h
  have he : p=4*N := by omega
  exact hn₄ (he ▸ hp)

end Erdos142Ambient
