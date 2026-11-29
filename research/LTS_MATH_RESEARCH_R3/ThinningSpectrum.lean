import StandardPhase
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

namespace LTS142.Thinning
open Finset Erdos142Fourier
open scoped ComplexConjugate
variable {p : ℕ} [NeZero p] (χ : Character p)

def key : Fin 5 → ℤ := ![0,1,-1,2,-2]
def amp : Fin 5 → ℤ := ![4,1,1,-1,-1]

noncomputable def profile (x : ZMod p) : ℝ :=
    (4+2*(χ.val x).re-2*(χ.val (2*x)).re)/8

theorem profile_range (x : ZMod p) : 0≤profile χ x ∧ profile χ x≤1 := by
  have small (z : ZMod p) : -1≤(χ.val z).re ∧ (χ.val z).re≤1 := by
    apply abs_le.mp; exact (Complex.abs_re_le_norm _).trans_eq (χ.norm_one _)
  dsimp [profile]; constructor <;> linarith only [small x,small (2*x)]

noncomputable def term (i : Fin 5) (x : ZMod p) := (amp i:ℂ)*χ.val ((key i:ZMod p)*x)

theorem expansion (x : ZMod p) : 8*(profile χ x:ℂ)=∑ i, term χ i x := by
  simp [Fin.sum_univ_succ,term,amp,key,χ.zero,←χ.conj_neg,profile]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem phase_pair (a b : ZMod p) :
    (∑ x, ∑ h, χ.val (a*x+b*h))=(if a=0 ∧ b=0 then (p:ℂ)^2 else 0) := by
  simp_rw [χ.add,←mul_sum,χ.orth,←sum_mul,χ.orth]
  split_ifs <;> simp_all [pow_two]

theorem terms_twice (i j k : Fin 5) :
    (∑ x : ZMod p, ∑ h : ZMod p, term χ i x*term χ j (x+h)*term χ k (x+2*h))=
      (amp i:ℂ)*amp j*amp k*
        (if ((key i+key j+key k:ℤ):ZMod p)=0 ∧ ((key j+2*key k:ℤ):ZMod p)=0 then (p:ℂ)^2 else 0) := by
  have one (x h : ZMod p) :
      term χ i x*term χ j (x+h)*term χ k (x+2*h)=
      ((amp i:ℂ)*amp j*amp k)*χ.val (((key i+key j+key k:ℤ):ZMod p)*x+
                                  ((key j+2*key k:ℤ):ZMod p)*h) := by
    unfold term
    have z := congrArg χ.val (show (key i:ZMod p)*x+(key j:ZMod p)*(x+h)+(key k:ZMod p)*(x+2*h)=
      ((key i+key j+key k:ℤ):ZMod p)*x+((key j+2*key k:ℤ):ZMod p)*h by push_cast; ring)
    simp only [χ.add] at z ⊢
    linear_combination (amp i:ℂ)*amp j*amp k*z
  simp_rw [one,←mul_sum,phase_pair]

theorem small_mod {n : ℤ} (hn : |n|<(p:ℤ)) : ((n:ℤ):ZMod p)=0 ↔ n=0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h; by_contra ne
    have hpos : 0 < |n| := abs_pos.mpr ne
    have d : (p:ℤ) ∣ |n| := by simpa only [Int.natCast_natAbs] using Int.dvd_natAbs.mpr h
    have too := Int.le_of_dvd hpos d; omega
  · rintro rfl; exact dvd_zero _

theorem sum_modes_cube :
    (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
      if key i+key j+key k=0 ∧ key j+2*key k=0 then amp i*amp j*amp k else 0)=62 := by decide

theorem key_bounds (i : Fin 5) : -2≤key i ∧ key i≤2 := by fin_cases i <;> decide

end LTS142.Thinning
