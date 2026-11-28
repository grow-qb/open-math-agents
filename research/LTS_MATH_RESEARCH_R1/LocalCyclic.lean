import LocalFrameNat

/-! Exact transfer of the weighted local count from integer midpoints to a
cyclic group, using canonical representatives. Triple enumeration avoids
choosing an inverse of two. No primality assumption is needed. -/
namespace Erdos142LocalNat

def occupied (m : Nat) (A : Nat → Bool) (i : Nat) : Nat :=
  if A i then height m i else 0

def cyclicTerm (p m : Nat) (A : Nat → Bool) (x z y : Nat) : Nat :=
  if (x+z)%p = (2*y)%p then occupied m A x * occupied m A y * occupied m A z else 0

def cyclicCount (p m : Nat) (A : Nat → Bool) : Nat :=
  countGrid p fun x z => sumN p (cyclicTerm p m A x z)

theorem sumN_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    sumN n f = sumN n g :=
  Nat.le_antisymm (sumN_mono fun i hi => Nat.le_of_eq (h i hi))
    (sumN_mono fun i hi => Nat.le_of_eq (h i hi).symm)

theorem sumN_trim {n p : Nat} (hn : n ≤ p) (f : Nat → Nat)
    (hzero : ∀ i, n ≤ i → i < p → f i = 0) : sumN p f = sumN n f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [sumN_append]
  have h := sumN_congr (g := fun _ => 0) (fun i (hi : i < k) =>
    hzero (n+i) (by omega) (by omega))
  rw [h, sumN_zero, Nat.add_zero]

theorem grid_trim {n p : Nat} (hn : n ≤ p) (f : Nat → Nat → Nat)
    (hzero : ∀ x z, n ≤ x ∨ n ≤ z → f x z = 0) : countGrid p f = countGrid n f := by
  unfold countGrid
  have hx (x : Nat) (hx : n ≤ x) (_ : x < p) : sumN p (f x) = 0 := by
    have h := sumN_congr (g := fun _ => 0) (fun z (_ : z < p) => hzero x z (Or.inl hx))
    simpa only [sumN_zero] using h
  rw [sumN_trim hn _ hx]
  exact sumN_congr fun x _ => sumN_trim hn _ fun z hz _ => hzero x z (Or.inr hz)

theorem height_outside {m x : Nat} (hx : 2*m ≤ x) : height m x = 0 := by
  unfold height
  omega

theorem cell_outside {m x z : Nat} (h : 2*m ≤ x ∨ 2*m ≤ z) (A : Nat → Bool) :
    actualCell m A x z = 0 := by
  rcases h with hx | hz
  · simp [actualCell, tripleHeight, height_outside hx]
  · simp [actualCell, tripleHeight, height_outside hz]

theorem integer_term (m : Nat) (A : Nat → Bool) (x z y : Nat) :
    (if x+z = 2*y then occupied m A x * occupied m A y * occupied m A z else 0) =
    if y = (x+z)/2 then actualCell m A x z else 0 := by
  by_cases h : x+z=2*y
  · have hy : y=(x+z)/2 := by omega
    have hpar : (x+z)%2=0 := by omega
    simp only [if_pos h, actualCell, active, hpar, beq_self_eq_true,
      Bool.true_and, ← hy, tripleHeight, occupied]
    cases A x <;> cases A y <;> cases A z <;> simp
  · by_cases hy : y=(x+z)/2
    · have hpar : (x+z)%2≠0 := by omega
      rw [if_neg h, if_pos hy]; simp [actualCell, active, hpar]
    · simp [h, hy]

theorem cyclicTerm_eq {p m : Nat} (hp : 4*m < p) (A : Nat → Bool) (x z y : Nat) :
    cyclicTerm p m A x z y = if y=(x+z)/2 then actualCell m A x z else 0 := by
  rw [← integer_term]
  by_cases hx : 2*m ≤ x
  · simp [cyclicTerm, occupied, height_outside hx]
  by_cases hz : 2*m ≤ z
  · simp [cyclicTerm, occupied, height_outside hz]
  by_cases hy : 2*m ≤ y
  · simp [cyclicTerm, occupied, height_outside hy]
  unfold cyclicTerm
  rw [Nat.mod_eq_of_lt (show x+z < p by omega), Nat.mod_eq_of_lt (show 2*y < p by omega)]

/-- The cyclic triple sum on the representatives coincides with the original
integer count for every modulus p>4m. -/
theorem cyclicCount_eq {p m : Nat} (hp : 4*m < p) (A : Nat → Bool) :
    cyclicCount p m A = weightedCount m A := by
  have row (x z : Nat) (hx : x < p) (hz : z < p) :
      sumN p (cyclicTerm p m A x z) = actualCell m A x z := by
    simp only [funext (cyclicTerm_eq hp A x z), sumN_single, if_pos (show (x+z)/2 < p by omega)]
  unfold cyclicCount weightedCount
  calc
    _ = countGrid p (actualCell m A) := sumN_congr fun x hx => sumN_congr fun z hz => row x z hx hz
    _ = _ := grid_trim (by omega) _ fun x z h => cell_outside (by omega) A

theorem cyclic_local_deficit {p m : Nat} (hp : 4*m < p) (A : Nat → Bool)
    (hdense : 64*m^3 ≤ (mass m A)^2)
    (hsparse : 64*m^4 * offCount m A ≤ (mass m A)^3) :
    (mass m A)^3 * m^5 + 32*m^6 * cyclicCount p m A ≤
      32 * (mass m A)^3 * cyclicCount p m (fun _ => true) := by
  simpa only [cyclicCount_eq hp] using local_deficit m A hdense hsparse

theorem sumN_const (n c : Nat) : sumN n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp [sumN, ih, Nat.succ_mul]

theorem total_height (m : Nat) : mass m (fun _ => true) = m^2 := by
  unfold mass
  simp only [if_true]
  change sumN (2*m) (height m) + height m (2*m) = m^2
  rw [height_outside (Nat.le_refl _), Nat.add_zero, Nat.two_mul, sumN_append, ← sumN_add]
  have h := sumN_congr (n := m) (f := fun i => height m i + height m (m+i))
    (g := fun _ => m) (fun i hi => by unfold height; omega)
  rw [h, sumN_const, Nat.pow_two]

end Erdos142LocalNat
