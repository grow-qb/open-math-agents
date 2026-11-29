import MinimizerCoordinates
import ThinningAffine
import Mathlib.Data.Nat.Prime.Infinite

namespace LTS142.Minimizers
open Finset LTS142.Thinning Erdos142Fourier

theorem sparse_minimizer {N : ℕ} {A S : Finset ℕ} (hs : S⊆A) (ne : S.Nonempty)
    (H : ∀ T ⊆ A, T.Nonempty → (S.card+(AP N S).card)*T.card^3≤(T.card+(AP N T).card)*S.card^3) :
    (AP N S).card≤96*S.card := by
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max N 6+1)
  haveI : Fact p.Prime := ⟨hprime⟩
  have h6 : 6<p := by omega
  let χ := standardCharacter p
  let Ω := ZMod p × ZMod p
  let w (v : Ω) (i : S) := atPoint χ v i.val
  let X (v : Ω) := population (w v)
  let Y (v : Ω) := edges (univ : Finset (AP N S)) edge (w v)
  let z : ℝ := (p:ℝ)^2
  let s : ℝ := S.card
  let t : ℝ := (AP N S).card
  have hz : 0<z := by dsimp [z]; positivity
  have hspos : 0<s := by dsimp [s]; exact_mod_cast card_pos.mpr ne
  have htpos : 0≤t := by dsimp [t]; positivity
  have wz (v : Ω) (i : S) : 0≤w v i ∧ w v i≤1 := profile_range χ _
  have m₁ : 2*(∑ v, X v)=s*z := by
    change 2*(∑ v, ∑ i, w v i)=_
    rw [sum_comm,mul_sum]
    simp_rw [show ∀ i : S, 2*(∑ v, w v i)=z from fun i => first_affine χ h6 i.val]
    simp [s]
  have m₃ : 256*(∑ v, Y v)=31*t*z := by
    change 256*(∑ v, ∑ j : AP N S, ∏ i∈edge j,w v i)=_
    simp_rw [prod_edge]; rw [sum_comm,mul_sum]
    have row (j : AP N S) : 256*(∑ v, w v (start j)*w v (mid j)*w v (last j))=31*z := by
      have hd := (ap_mem.mp j.prop).2.1
      apply third_affine χ h6 j.val.1 j.val.2 hd.1
      exact lt_of_le_of_lt hd.2 (by omega)
    simp_rw [row]; simp [t]; ring
  have mass : (∑ _v : Ω, (1/z:ℝ))=1 := by simp [Ω,z,Fintype.card_prod,pow_two,one_div]; field_simp
  have j := cube_jensen (fun _ : Ω => 1/z) X (fun _ => by positivity) mass
    (fun v => sum_nonneg (fun i _ => (wz v i).1))
  simp only [←mul_sum] at j
  have mx : 1/z*(∑ v, X v)=s/2 := by field_simp; linarith only [m₁]
  rw [mx] at j
  have sum := sum_le_sum (s:=(univ : Finset Ω)) (fun v _ => minimal_weights hs H (w v) (wz v))
  change (∑ v, (s+t)*(X v)^3)≤∑ v, s^3*(X v+Y v) at sum
  simp only [←mul_sum,sum_add_distrib] at sum
  have high : (s+t)*(s/2)^3≤s^3*(s/2+31*t/256) := by
    have low := mul_le_mul_of_nonneg_left j (by linarith : 0≤s+t)
    have upper := (mul_le_mul_of_nonneg_left sum (le_of_lt (by positivity : 0<1/z)))
    have my : 1/z*(∑ v, Y v)=31*t/256 := by field_simp; linarith only [m₃]
    calc _ ≤ (s+t)*(1/z*(∑ v, X v^3)) := low
         _ = 1/z*((s+t)*(∑ v, X v^3)) := by ring
         _ ≤ _ := upper
         _ = s^3*(s/2+31*t/256) := by rw [←mx,←my]; ring
  have fin : t≤96*s := by
    apply le_of_mul_le_mul_left (a:=s^3) _ (by positivity)
    linarith only [show s^3*t≤s^3*(96*s) by nlinarith only [high]]
  dsimp [t,s] at fin; exact_mod_cast fin
end LTS142.Minimizers
