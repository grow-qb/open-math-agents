import BalancedOrbit
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace LTS142.DigitCeiling
open Finset

noncomputable def tally {C V : Type*} [Fintype C] [DecidableEq V] (v : C → V) (x : V) : ℕ :=
  ∑ c, if v c=x then 1 else 0

theorem tally_total {C V : Type*} [Fintype C] [Fintype V] [DecidableEq V] (v : C → V) :
    ∑ x, tally v x=Fintype.card C := by
  classical
  unfold tally; rw [sum_comm]; simp

theorem tally_eq_count {n p : ℕ} [NeZero p] (v : Fin n → ZMod p) (x : ZMod p) :
    tally v x=LTS142.Exceptional.count v x := by
  classical
  simp [tally,LTS142.Exceptional.count]

theorem tally_reindex {B C V : Type*} [Fintype B] [Fintype C] [DecidableEq V]
    (e : B ≃ C) (v : C → V) (x : V) : tally (fun b => v (e b)) x=tally v x := by
  exact e.sum_comp (fun c => if v c=x then (1:ℕ) else 0)

theorem tally_fill {C V : Type*} [Fintype C] [Fintype V] [DecidableEq V]
    (v : C → V) (pad : V → ℕ) (x : V) :
    tally (Sum.elim v (fun z : (y : V) × Fin (pad y) => z.1)) x=tally v x+pad x := by
  classical
  unfold tally
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Fintype.sum_sigma]
  congr 1
  calc
    _ = ∑ y : V, if y=x then pad y else 0 := by
      apply sum_congr rfl; intro y _
      by_cases e : y=x <;> simp [e]
    _ = _ := by simp

def typeSet {p n : ℕ} (T : ZMod p → ℕ) : Set (Fin n → ZMod p) :=
  {v | ∀ z, LTS142.Exceptional.count v z=T z}

/-- Add the same constant coordinates to every point of a progression.
Every dominating frequency profile consequently contains a nontrivial
progression in its complete coordinate-permutation orbit. -/
theorem orbit_padding {C : Type*} [Fintype C] {p k n : ℕ} [Fact p.Prime]
    (hk : 2≤k) (hkp : k≤p) (a d : C → ZMod p) (nonzero : ∃ c, d c≠0)
    (base target : ZMod p → ℕ)
    (counts : ∀ (i : Fin k) z, tally (fun c => a c+(i.val:ZMod p)*d c) z=base z)
    (room : ∀ z, base z≤target z) (size : ∑ z, target z=n) :
    ¬(typeSet (n:=n) target).IsAPOfLengthFree k := by
  classical
  let pad (z : ZMod p) := target z-base z
  let U := C ⊕ ((x : ZMod p) × Fin (pad x))
  let A : U → ZMod p := Sum.elim a (fun z => z.1)
  let D : U → ZMod p := Sum.elim d (fun _ => 0)
  have filled (i : Fin k) (z : ZMod p) :
      tally (fun u => A u+(i.val:ZMod p)*D u) z=target z := by
    have eq : (fun u => A u+(i.val:ZMod p)*D u)=Sum.elim
        (fun c => a c+(i.val:ZMod p)*d c) (fun w : (y : ZMod p) × Fin (pad y) => w.1) := by
      funext u; cases u <;> simp [A,D]
    rw [eq,tally_fill,counts]; dsimp [pad]; have := room z; omega
  have card : Fintype.card U=n := by
    let i : Fin k := ⟨0,by omega⟩
    rw [←tally_total (fun u => A u+(i.val:ZMod p)*D u)]
    simpa only [filled] using size
  let e : Fin n ≃ U := (Fintype.equivFinOfCardEq card).symm
  obtain ⟨c,hc⟩ := nonzero
  apply vector_obstruction hk hkp (A ∘ e) (D ∘ e) ⟨e.symm (.inl c),by simpa [Function.comp_apply,D] using hc⟩
  intro i z
  rw [←tally_eq_count]
  change tally (fun u => A (e u)+i.val • D (e u)) z=_
  simp only [nsmul_eq_mul]
  exact (tally_reindex e (fun u => A u+(i.val:ZMod p)*D u) z).trans (filled i z)

end LTS142.DigitCeiling
