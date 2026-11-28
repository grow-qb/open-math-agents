import LocalFrameNat

/-! Boundary counting for a sharp interval baseline translated on a cyclic
group. Coordinates are its ordinary representatives 0,...,p-1. -/
namespace Erdos142LocalNat

def intervalBit (lo len x : Nat) : Nat :=
  if lo ≤ x ∧ x < lo+len then 1 else 0

theorem intervalBit_sum (n lo len : Nat) :
    sumN n (intervalBit lo len) = min n (lo+len) - min n lo := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN, ih, intervalBit]; split <;> omega

def edge (N p R x : Nat) : Bool :=
  decide (x < R ∨ p-R ≤ x ∨ (N-R ≤ x ∧ x < N+R))

/-- The low and high ends of the residue range and the two sides of the
interval cutoff contribute at most 4R representatives in total. -/
theorem edge_count (N p R : Nat) :
    sumN p (fun x => if edge N p R x then 1 else 0) ≤ 4*R := by
  let f := fun x => intervalBit 0 R x + intervalBit (p-R) R x + intervalBit (N-R) (2*R) x
  have h (x : Nat) (hx : x < p) : (if edge N p R x then 1 else 0) ≤ f x := by
    unfold edge f intervalBit
    simp only [decide_eq_true_eq]
    split <;> split <;> split <;> split <;> omega
  apply Nat.le_trans (sumN_mono h)
  dsimp [f]
  rw [sumN_add, sumN_add]
  simp only [intervalBit_sum]
  omega

/-- Outside the counted boundary, every translated baseline value agrees with
the original value. This holds for all signed shifts of size at most R. -/
theorem stable_interval {N p R x : Nat} (hx : x < p) (hg : edge N p R x = false)
    (s : Int) (hs : -(R : Int) ≤ s ∧ s ≤ R) :
    (((x:Int)+s) % (p:Int)).toNat < N ↔ x < N := by
  unfold edge at hg
  simp only [decide_eq_false_iff_not] at hg
  have hnon : 0 ≤ (x:Int)+s := by omega
  have hlt : (x:Int)+s < (p:Int) := by omega
  rw [Int.emod_eq_of_lt hnon hlt]
  omega

end Erdos142LocalNat
