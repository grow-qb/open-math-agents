import WindowEdges
import GlobalMass
import ArcCard
import Mathlib.Data.Int.Interval

namespace Erdos142Window
open Finset
variable {p : ℕ} [NeZero p]

def liftSet (p : ℕ) [NeZero p] (A : Finset ℕ) : Finset (ZMod p) :=
  univ.filter fun x => x.val∈A

@[simp] theorem mem_lift (A : Finset ℕ) (x : ZMod p) : x∈liftSet p A ↔ x.val∈A := by simp [liftSet]

theorem card_lift (A : Finset ℕ) (h : ∀ x∈A, x<p) : (liftSet p A).card=A.card := by
  apply Nat.le_antisymm
  · exact card_le_card_of_injOn ZMod.val (fun _ hx => (mem_lift ..).mp hx) (ZMod.val_injective p).injOn
  · apply card_le_card_of_injOn (fun n : ℕ => (n:ZMod p))
    · intro a ha
      change a ∈ A at ha
      apply (mem_lift ..).mpr
      simpa only [ZMod.val_natCast_of_lt (h a ha)] using ha
    · intro a ha b hb hab
      simpa only [ZMod.val_natCast_of_lt (h a ha),ZMod.val_natCast_of_lt (h b hb)] using congrArg ZMod.val hab

def interval (p N : ℕ) [NeZero p] := liftSet p (Icc 1 N)

theorem card_interval {N : ℕ} (hN : N<p) : (interval p N).card=N := by
  rw [interval,card_lift _ (fun _ h => lt_of_le_of_lt (mem_Icc.mp h).2 hN)]
  simp

def badCenters (N R : ℕ) : Finset (ZMod p) :=
  univ.filter fun x => Erdos142LocalNat.edge N p R (x-1).val

theorem card_bad (N R : ℕ) : (badCenters (p := p) N R).card ≤ 4*R := by
  let T := range R ∪ Ico (p-R) p ∪ Ico (N-R) (N+R)
  have h : (badCenters (p := p) N R).card ≤ T.card := by
    apply card_le_card_of_injOn (fun x : ZMod p => (x-1).val)
    · intro x hx
      have hh := (mem_filter.mp hx).2
      simp only [Erdos142LocalNat.edge, decide_eq_true_eq] at hh
      have hxp := ZMod.val_lt (x-1)
      simp only [T, mem_coe, mem_union, mem_range, mem_Ico]
      omega
    · intro x _ y _ hh
      exact sub_left_inj.mp ((ZMod.val_injective p) hh)
  have h₁ := card_union_le (range R) (Ico (p-R) p)
  have h₂ := card_union_le (range R ∪ Ico (p-R) p) (Ico (N-R) (N+R))
  simp only [card_range,Nat.card_Ico] at h₁ h₂
  dsimp [T] at h
  omega

theorem interval_pred {N : ℕ} (hp : 1 < p) (hN : N<p) (x : ZMod p) :
    x ∈ interval p N ↔ (x-1).val < N := by
  have : Fact (1<p) := ⟨hp⟩
  simp only [interval,mem_lift,mem_Icc]
  by_cases hx : 1 ≤ x.val
  · rw [ZMod.val_sub (b := (1:ZMod p)) (by simpa only [ZMod.val_one] using hx), ZMod.val_one]
    omega
  · have he : x=0 := (ZMod.val_eq_zero x).mp (by omega)
    subst x
    have hv : (-1:ZMod p).val = p-1 := by
      have hcast : ((p-1:ℕ):ZMod p) = -1 := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self,Nat.cast_one,zero_sub]
      rw [← hcast,ZMod.val_natCast_of_lt (by omega)]
    simp only [ZMod.val_zero,zero_sub,hv]
    omega

theorem stable_baseline {N R : ℕ} (hp : 1<p) (hN : N<p) {x : ZMod p}
    (hx : x∉badCenters N R) {t : ℤ} (ht : -(R:ℤ)≤t ∧ t≤R) :
    x+(t:ZMod p) ∈ interval p N ↔ x ∈ interval p N := by
  rw [interval_pred hp hN,interval_pred hp hN]
  let y := x-1
  have hgood : Erdos142LocalNat.edge N p R y.val = false := by
    have hh : ¬ Erdos142LocalNat.edge N p R y.val = true := by
      intro h; apply hx; exact mem_filter.mpr ⟨mem_univ _,h⟩
    simpa using hh
  have he : x+(t:ZMod p)-1 = (((y.val:ℤ)+t:ℤ):ZMod p) := by
    simp only [Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val,y]; ring
  have hv := ZMod.val_intCast (n := p) ((y.val:ℤ)+t)
  rw [he]
  simpa only [← hv,Int.toNat_natCast] using
    Erdos142LocalNat.stable_interval (ZMod.val_lt y) hgood t ht

end Erdos142Window
