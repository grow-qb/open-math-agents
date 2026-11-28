import FiniteSpectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! The specific character e(x/p), with a quantitative bound at the generator.
The character instance below constructs every finite identity required by the
Fourier algebra from the specified complex exponential. -/
namespace Erdos142Fourier
open Finset
open scoped ComplexConjugate Real
variable {p : ℕ} [NeZero p]

noncomputable def eNat (p n : ℕ) : ℂ := Complex.exp (2*Real.pi*Complex.I*n/p)

theorem eNat_add (p n m : ℕ) : eNat p (n+m) = eNat p n*eNat p m := by
  unfold eNat
  rw [← Complex.exp_add, Nat.cast_add]; congr 1; ring

theorem eNat_mod (p n : ℕ) [NeZero p] : eNat p (n%p) = eNat p n := by
  have hp : p ≠ 0 := NeZero.ne p
  have he : eNat p (p*(n/p)) = 1 :=
    (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hp).mpr (dvd_mul_right _ _)
  calc
    _ = eNat p (n%p)*eNat p (p*(n/p)) := by rw [he,mul_one]
    _ = eNat p n := by rw [← eNat_add, Nat.mod_add_div]

noncomputable def canonical (x : ZMod p) := eNat p x.val

omit [NeZero p] in
theorem canonical_zero : canonical (0 : ZMod p) = 1 := by simp [canonical, eNat]
theorem canonical_add (x y : ZMod p) : canonical (x+y) = canonical x*canonical y := by
  simp only [canonical, ZMod.val_add, eNat_mod, eNat_add]

omit [NeZero p] in
theorem canonical_norm (x : ZMod p) : ‖canonical x‖=1 := by
  have h : (2*Real.pi*Complex.I*(x.val:ℂ)/p) =
      ((2*Real.pi*(x.val:ℝ)/(p:ℝ):ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [canonical,eNat,h,Complex.norm_exp_ofReal_mul_I]

theorem canonical_conj (x : ZMod p) : conj (canonical x) = canonical (-x) := by
  apply mul_left_cancel₀ (a := canonical x) (by simp [canonical,eNat,Complex.exp_ne_zero])
  rw [Complex.mul_conj, ← Complex.sq_norm, canonical_norm, ← canonical_add]
  simp [canonical_zero]

theorem canonical_orth (a : ZMod p) :
    (∑ x : ZMod p, canonical (a*x)) = if a=0 then (p:ℂ) else 0 := by
  classical
  by_cases ha : a=0
  · simp [ha,canonical_zero]
  rw [if_neg ha]
  have hne : canonical a ≠ 1 := by
    intro he
    have hd := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (NeZero.ne p)).mp he
    have hval : 0 < a.val := Nat.pos_of_ne_zero fun h => ha ((ZMod.val_eq_zero a).mp h)
    have := Nat.le_of_dvd hval hd
    exact (Nat.not_le_of_gt (ZMod.val_lt a)) this
  set S := ∑ x : ZMod p, canonical (a*x)
  have hh : S = S * canonical a := by
    calc
      _ = ∑ x : ZMod p, canonical (a*(x+1)) :=
        by
        have hs := Equiv.sum_comp (Equiv.addRight (1:ZMod p)) (fun x : ZMod p => canonical (a*x))
        exact hs.symm
      _ = S * canonical a := by simp [S,mul_add,canonical_add,sum_mul]
  have hzero : S*(canonical a-1)=0 := by rw [mul_sub,mul_one,← hh,sub_self]
  exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hne)

noncomputable def standardCharacter (p : ℕ) [NeZero p] : Character p where
  val := canonical
  zero := canonical_zero
  add := canonical_add
  conj_neg := canonical_conj
  norm_one := canonical_norm
  orth := canonical_orth

theorem generator_bound (hp : 8 ≤ p) :
    ‖(standardCharacter p).val 1-1‖ ≤ 16/(p:ℝ) := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have : Fact (1<p) := ⟨by omega⟩
  have hπ := Real.pi_le_four
  have hz : ‖(2*Real.pi*Complex.I/(p:ℂ))‖ ≤ 8/(p:ℝ) := by
    simp only [Complex.norm_div, Complex.norm_mul, Complex.norm_natCast,
      Complex.norm_I, Complex.norm_of_nonneg Real.pi_pos.le, mul_one]
    norm_num
    gcongr
    linarith
  have hp8 : (8:ℝ) ≤ p := by exact_mod_cast hp
  have hu : 8/(p:ℝ)≤1 := (div_le_iff₀ hp0).mpr (by linarith)
  have he := Complex.norm_exp_sub_one_le (hz.trans hu)
  change ‖eNat p (1:ZMod p).val - 1‖ ≤ _
  rw [ZMod.val_one, eNat, Nat.cast_one, mul_one]
  calc
    _ ≤ 2 * ‖2*Real.pi*Complex.I/(p:ℂ)‖ := he
    _ ≤ 2 * (8/(p:ℝ)) := by gcongr
    _ = _ := by ring

end Erdos142Fourier
