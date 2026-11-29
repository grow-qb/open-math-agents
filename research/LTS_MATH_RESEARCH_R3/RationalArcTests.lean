import MajorArcComparison
namespace LTS142.Charts
open Finset Erdos142Fourier
variable {q : ℕ} [NeZero q]

noncomputable def angularError (θ : ℝ) (A : Finset ℕ) (X : ℕ) : ℝ :=
  ‖(∑ x∈A, rotation θ x)-((A.card:ℂ)/X)*(∑ x∈Icc 1 X,rotation θ x)‖

theorem rational_phase (t : ℕ) (r : ℝ) (x : ℕ) :
    mixedPhase (standardCharacter q) (t:ZMod q) r x = rotation (2*Real.pi*t/q+r) x := by
  change eNat q (((t:ZMod q)*(x:ZMod q))).val*rotation r x=_
  rw [←Nat.cast_mul,ZMod.val_natCast,eNat_mod]
  unfold eNat rotation; rw [←Complex.exp_add]; congr 1; push_cast; ring

theorem angular_test {b M P : ℕ} {A : Finset ℕ} (weak : weakArcs (q:=q) b M P A)
    (d u : ℕ) (hd : 0<d) (div : d∣q) (r : ℝ) (small : (P:ℝ)*|r| *(q*M:ℕ)≤1) :
    (P:ℝ)*angularError (2*Real.pi*u/d+r) A (b*q*M)≤6*A.card := by
  obtain ⟨e,eq⟩:=div
  have eqR : (q:ℝ)=(d:ℝ)*e := by exact_mod_cast eq
  have ep : e≠0 := by intro he; rw [he,mul_zero] at eq; exact NeZero.ne q eq
  have equal : 2*Real.pi*((u*e:ℕ):ℝ)/q=2*Real.pi*u/d := by
    rw [eqR,Nat.cast_mul]; field_simp
  have src := weak ((u*e:ℕ):ZMod q) r small
  unfold arcError at src; simp_rw [rational_phase,equal] at src; exact src

theorem width_test {b M P W : ℕ} {A : Finset ℕ} (hb : 0<b) (weak : weakArcs (q:=q) b M P A)
    (width : P*W≤b) (d u : ℕ) (hd : 0<d) (div : d∣q) (r : ℝ)
    (small : |r| *((b*q*M:ℕ):ℝ)≤W) :
    (P:ℝ)*angularError (2*Real.pi*u/d+r) A (b*q*M)≤6*A.card := by
  apply angular_test weak d u hd div r
  have w : (P:ℝ)*W≤b := by exact_mod_cast width
  have m := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) P)
  have bp : (0:ℝ)<b := by exact_mod_cast hb
  apply le_of_mul_le_mul_left (a:=(b:ℝ)) _ bp
  push_cast at m ⊢; nlinarith only [m,w]
end LTS142.Charts
