import Std

/-! An ordered integer progression with fixed step Qe can occur in exactly
max(0, 2m-1-2|e|) translates of the open triangular window of radius m.
An explicit parametrization avoids treating translates as independent. -/
namespace Erdos142Frames

def admissible (m : Nat) (i e : Int) : Prop :=
  -(m : Int) < i ∧ i < m ∧ -(m : Int) < i+e ∧ i+e < m ∧
    -(m : Int) < i+2*e ∧ i+2*e < m

def firstIndex (m : Nat) (e : Int) : Int := 1-(m : Int) + max 0 (-2*e)

def multiplicity (m : Nat) (e : Int) := 2*m-1-2*e.natAbs

theorem admissible_iff (m : Nat) (i e : Int) :
    admissible m i e ↔ firstIndex m e ≤ i ∧ i < firstIndex m e + (multiplicity m e : Int) := by
  cases e with
  | ofNat d => simp only [admissible, firstIndex, multiplicity, Int.ofNat_eq_natCast, Int.natAbs_natCast]; omega
  | negSucc d => simp only [admissible, firstIndex, multiplicity, Int.natAbs_negSucc]; omega

def centerAt (m : Nat) (Q x e : Int) (t : Fin (multiplicity m e)) : Int :=
  x-Q*(firstIndex m e+(t.val : Int))

def validCenter (m : Nat) (Q x e a : Int) : Prop :=
  ∃ i : Int, admissible m i e ∧ x = a+Q*i

theorem validCenter_iff (m : Nat) (Q x e a : Int) :
    validCenter m Q x e a ↔ ∃ t : Fin (multiplicity m e), centerAt m Q x e t = a := by
  constructor
  · rintro ⟨i,hi,hx⟩
    obtain ⟨hlo,hhi⟩ := (admissible_iff m i e).mp hi
    let n := (i-firstIndex m e).toNat
    have hn : n < multiplicity m e := by dsimp [n]; omega
    refine ⟨⟨n,hn⟩, ?_⟩
    have hidx : firstIndex m e+(n : Int) = i := by dsimp [n]; omega
    change x-Q*(firstIndex m e+(n : Int))=a
    rw [hidx]; omega
  · rintro ⟨t,ht⟩
    refine ⟨firstIndex m e+(t.val : Int), (admissible_iff _ _ _).mpr ?_, ?_⟩
    · have h := t.isLt
      omega
    · unfold centerAt at ht; omega

theorem centerAt_injective (m : Nat) {Q : Int} (hQ : Q ≠ 0) (x e : Int)
    {s t : Fin (multiplicity m e)} (h : centerAt m Q x e s = centerAt m Q x e t) : s=t := by
  unfold centerAt at h
  have hp : Q*(firstIndex m e+(s.val : Int)) = Q*(firstIndex m e+(t.val : Int)) := by omega
  have he := Int.eq_of_mul_eq_mul_left hQ hp
  apply Fin.ext
  omega

theorem affine_progression (a Q i e : Int) :
    (a+Q*(i+e)) - (a+Q*i) = Q*e ∧ (a+Q*(i+2*e)) - (a+Q*(i+e)) = Q*e := by
  have h : Q*(2*e)=2*(Q*e) := by ac_rfl
  simp only [Int.mul_add, h]
  omega

theorem nonzero_step {Q e : Int} (hQ : Q ≠ 0) (he : e ≠ 0) : Q*e ≠ 0 :=
  Int.mul_ne_zero hQ he

theorem step_bound {m : Nat} {i e : Int} (h : admissible m i e) :
    e.natAbs < m := by
  unfold admissible at h
  cases e <;> simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast, Int.negSucc_eq] at * <;> omega

theorem small_multiple {p t : Int} (hp : 0 < p) (hl : -p < t) (hu : t < p)
    (hd : p ∣ t) : t=0 := by
  obtain ⟨k,rfl⟩ := hd
  by_cases hk : 0 < k
  · have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (by omega : 0 ≤ p)
    omega
  · by_cases hk' : k < 0
    · have h := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (by omega : 0 ≤ p)
      omega
    · have : k=0 := by omega
      simp [this]

/-- The local signed cyclic step lifts to the same signed integer step inside
the ambient interval. The midpoint congruence then gives the third term. -/
theorem lift_ambient_frame {N p x y z s : Int}
    (hp : 2*N < p) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N)
    (hz : 0 ≤ z ∧ z ≤ N) (hs : -N ≤ s ∧ s ≤ N)
    (hstep : p ∣ y-x-s) (hmid : p ∣ x+z-2*y) :
    y-x=s ∧ z-y=s := by
  have h₁ : y-x-s=0 := small_multiple (by omega) (by omega) (by omega) hstep
  have h₂ : x+z-2*y=0 := small_multiple (by omega) (by omega) (by omega) hmid
  omega

end Erdos142Frames
