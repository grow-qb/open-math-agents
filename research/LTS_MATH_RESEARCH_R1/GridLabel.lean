import ExactRotation

namespace Erdos142Ambient
open Finset

def cell (N B x : ℕ) := B*x/(N+1)
def cellRemainder (N B x : ℕ) := B*x%(N+1)
def gridCode (N B x : ℕ) := 4*B*x+cell N B x
def gridLabel (N Q B x : ℕ) : ZMod (4*(Q*B)) := (gridCode N B x:ℕ)

theorem cell_identity (N B x : ℕ) :
    cellRemainder N B x + (N+1)*cell N B x = B*x := Nat.mod_add_div ..

theorem cell_lt {N B x : ℕ} (hB : 0<B) (hx : x≤N) : cell N B x<B := by
  apply (Nat.div_lt_iff_lt_mul (by omega : 0<N+1)).mpr
  have hh := Nat.mul_le_mul_left B hx
  nlinarith only [hh,hB]

theorem cell_midpoint {x y z : ℕ} (h : x+z=2*y) (N B : ℕ) :
    |((gridCode N B x:ℕ):ℤ)+(gridCode N B z:ℕ)-2*(gridCode N B y:ℕ)|≤1 := by
  let c := cell N B
  let r := cellRemainder N B
  have hr (u) : r u < N+1 := Nat.mod_lt _ (by omega)
  have hrel := congrArg (fun t : ℕ => B*t) h
  have hrel' : (N+1)*(c x+c z)+r x+r z = (N+1)*(2*c y)+2*r y := by
    dsimp only [c,r]
    nlinarith only [cell_identity N B x,cell_identity N B y,cell_identity N B z,hrel]
  have hu : c x+c z≤2*c y+1 := by
    by_contra! hh
    have ht := Nat.mul_le_mul_left (N+1) (show 2*c y+2≤c x+c z by omega)
    nlinarith only [ht,hrel',hr y]
  have hl : 2*c y≤c x+c z+1 := by
    by_contra! hh
    have ht := Nat.mul_le_mul_left (N+1) (show c x+c z+2≤2*c y by omega)
    nlinarith only [ht,hrel',hr x,hr z]
  have hmain : 4*B*x+4*B*z=2*(4*B*y) := by nlinarith only [hrel]
  unfold gridCode
  change |((4*B*x+c x:ℕ):ℤ)+(4*B*z+c z:ℕ)-2*(4*B*y+c y:ℕ)|≤1
  exact abs_le.mpr ⟨by omega,by omega⟩

/-- Two equal labels force both the exact divisibility and the short-step
cutoff. Math uses the integer labels directly and needs no approximate comparisons. -/
theorem same_label_step {N Q B x d : ℕ} (hQ : 0<Q) (hB : 0<B) (hx : x+d≤N)
    (he : gridLabel N Q B x = gridLabel N Q B (x+d)) : Q∣d ∧ B*d≤N := by
  let c := cell N B
  have hcx : c x<B := cell_lt hB (by omega)
  have hcy : c (x+d)<B := cell_lt hB hx
  have hz : ((gridCode N B (x+d):ℤ):ZMod (4*(Q*B))) - ((gridCode N B x:ℤ):ZMod (4*(Q*B)))=0 := by
    simpa only [gridLabel,Int.cast_natCast,sub_eq_zero] using he.symm
  rw [← Int.cast_sub] at hz
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  simp only [gridCode,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hk
  have hc : (4*(B:ℤ)) ∣ (c (x+d):ℤ)-c x := by
    refine ⟨(Q:ℤ)*k-d,?_⟩
    change (cell N B (x+d):ℤ)-cell N B x=_
    nlinarith only [hk]
  have hec := Int.eq_zero_of_abs_lt_dvd hc (abs_lt.mpr ⟨by omega,by omega⟩)
  have hEq : c x=c (x+d) := by omega
  have hfour : (4*(B:ℤ))*(d:ℤ)=4*(B:ℤ)*((Q:ℤ)*k) := by
    change (cell N B (x+d):ℤ)-cell N B x=0 at hec
    nlinarith only [hk,hec]
  have hdz := mul_left_cancel₀ (by positivity : (4*(B:ℤ))≠0) hfour
  have hrem : cellRemainder N B (x+d)<N+1 := Nat.mod_lt _ (by omega)
  have h1 := cell_identity N B x
  have h2 := cell_identity N B (x+d)
  change cell N B x = cell N B (x+d) at hEq
  rw [← hEq] at h2
  exact ⟨by exact_mod_cast (show (Q:ℤ)∣(d:ℤ) from ⟨k,hdz⟩),by nlinarith only [h1,h2,hrem]⟩

end Erdos142Ambient
