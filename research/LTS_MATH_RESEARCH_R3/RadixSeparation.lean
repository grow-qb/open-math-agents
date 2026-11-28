import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace LTS142.TwoArc

/-- Among successive radix multiples of a nonzero group element, the last
nonzero one is killed by multiplication by the radix. -/
theorem last_multiple {B n P : ℕ} (hP : B^n=P) {x : ZMod P} (hx : x≠0) :
    ∃ i : Fin n, (B:ZMod P)^i.val*x≠0 ∧ (B:ZMod P)*((B:ZMod P)^i.val*x)=0 := by
  have hn : (B:ZMod P)^n*x=0 := by
    rw [← Nat.cast_pow,hP,ZMod.natCast_self,zero_mul]
  by_contra! h
  have hchain : ∀ j≤n, (B:ZMod P)^j*x≠0 := by
    intro j
    induction j with
    | zero => simpa using (fun _ : 0≤n => hx)
    | succ j ih =>
      intro hj
      have hh := h ⟨j,by omega⟩ (ih (by omega))
      simpa only [pow_succ',mul_assoc] using hh
  exact hchain n le_rfl hn

/-- Every congruent integer lift of this coordinate has magnitude at least
P/B. The conclusion remains valid for an odd composite radix. -/
theorem radix_separation {B n P R : ℕ} (hB : 0<B) (hr : B*R=P) (hP : B^n=P)
    {x : ZMod P} (hx : x≠0) (displacement : Fin n → ℤ)
    (hd : ∀ i, ((displacement i:ℤ):ZMod P)=(B:ZMod P)^i.val*x) :
    ∃ i, (R:ℤ)^2≤(displacement i)^2 := by
  obtain ⟨i,hi,hbi⟩ := last_multiple hP hx
  have hdivP : (P:ℤ)∣(B:ℤ)*displacement i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    simpa only [Int.cast_mul,Int.cast_natCast,hd] using hbi
  have he : (B:ℤ)*R=P := by exact_mod_cast hr
  rw [← he] at hdivP
  obtain ⟨t,ht⟩ := hdivP
  have hB' : (0:ℤ)<B := by exact_mod_cast hB
  have ht' : displacement i=(R:ℤ)*t := by
    apply mul_left_cancel₀ (ne_of_gt hB') (a:=(B:ℤ))
    simpa only [mul_assoc] using ht
  have hn : displacement i≠0 := by
    intro hh
    have := hd i
    rw [hh,Int.cast_zero] at this
    exact hi this.symm
  have habs : 0 < |displacement i| := abs_pos.mpr hn
  have hl := Int.le_of_dvd habs ((dvd_abs _ _).mpr (show (R:ℤ)∣displacement i from ⟨t,ht'⟩))
  refine ⟨i,?_⟩
  rw [← sq_abs (displacement i)]
  exact pow_le_pow_left₀ (by positivity) hl 2

end LTS142.TwoArc
