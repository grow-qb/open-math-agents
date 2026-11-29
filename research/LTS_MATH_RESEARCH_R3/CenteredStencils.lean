import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import StationaryFirings
import OrbitPadding

namespace LTS142.DigitCeiling
open Finset

def offset {p : ℕ} (x d : ZMod p) (i : ℤ) := x+(i:ZMod p)*d

def start4 : Fin 4 → ℤ := ![-2,1,-1,2]
def sign4 : Fin 4 → ℤ := ![1,-1,1,-1]

theorem four_stencil {p : ℕ} (x d : ZMod p) (f : ZMod p → ℤ) (i : Fin 4) :
    (∑ b : Fin 4, f (offset x d (start4 b+(i.val:ℤ)*sign4 b)))=
      f (offset x d (-1))+f (offset x d 1)+2*f x+
        (if i.val=0 ∨ i.val=3 then f (offset x d (-2))+f (offset x d 2)-2*f x else 0) := by
  fin_cases i <;> norm_num [start4,sign4,Fin.sum_univ_succ,offset] <;> ring

def start3 : Fin 2 → ℤ := ![-1,1]
def sign3 : Fin 2 → ℤ := ![1,-1]

theorem three_stencil {p : ℕ} (x d : ZMod p) (f : ZMod p → ℤ) (i : Fin 3) :
    (∑ b : Fin 2, f (offset x d (start3 b+(i.val:ℤ)*sign3 b)))=
      2*f x+(if i.val=1 then 0 else f (offset x d (-1))+f (offset x d 1)-2*f x) := by
  fin_cases i <;> norm_num [start3,sign3,Fin.sum_univ_succ,offset] <;> ring

/-- A recurrent buffered core produces a genuine balanced nonconstant
four-progression orbit. Padding then embeds it into every dominating type. -/
theorem stencil_table {k b p : ℕ} (S : Finset (ZMod p)) (hS : S.Nonempty)
    (step : ↑S → ZMod p) (hnz : ∀ x, step x≠0) (left right : ↑S → ↑S)
    (starts signs : Fin b → ℤ) (active : Fin k → Bool)
    (g : (ZMod p → ℤ) → ↑S → ℤ)
    (decomp : ∀ (f : ZMod p → ℤ) (x : ↑S) (i : Fin k),
      (∑ c, f (offset x.val (step x) (starts c+(i.val:ℤ)*signs c)))=g f x+
        (if active i then f (left x).val+f (right x).val-2*f x.val else 0))
    (c0 : Fin b) (hsign : signs c0=1) (hk : 0<k) :
    ∃ (n : ℕ) (a d : Fin n × Fin b → ZMod p) (base : ZMod p → ℕ),
      (∃ c, d c≠0) ∧ (∀ (i : Fin k) z, tally (fun c => a c+(i.val:ZMod p)*d c) z=base z) ∧
      ∀ c : Fin n × Fin b, ∃ x : ↑S, ∀ i : Fin k,
        a c+(i.val:ZMod p)*d c=offset x.val (step x) (starts c.2+(i.val:ℤ)*signs c.2) := by
  classical
  let : Nonempty (↑S) := hS.to_subtype
  obtain ⟨n,v,hn,fire⟩ := stationary_firings left right
  let A (c : Fin n × Fin b) := offset (v c.1.val).val (step (v c.1.val)) (starts c.2)
  let D (c : Fin n × Fin b) := (signs c.2:ZMod p)*step (v c.1.val)
  let word (i : Fin k) (c : Fin n × Fin b) := A c+(i.val:ZMod p)*D c
  have term (i : Fin k) (c : Fin n × Fin b) :
      word i c=offset (v c.1.val).val (step (v c.1.val)) (starts c.2+(i.val:ℤ)*signs c.2) := by
    dsimp [word,A,D,offset]; push_cast; ring
  have same (f : ZMod p → ℤ) (i : Fin k) :
      (∑ c, f (word i c))=∑ j : Fin n, g f (v j.val) := by
    rw [Fintype.sum_prod_type]; simp_rw [term]
    have h (j : Fin n) := decomp f (v j.val) i
    simp_rw [h,sum_add_distrib]
    have zero : (∑ j : Fin n, (f (left (v j.val)).val+f (right (v j.val)).val-2*f (v j.val).val))=0 := by
      let G (j : ℕ) := f (left (v j)).val+f (right (v j)).val-2*f (v j).val
      exact (Fin.sum_univ_eq_sum_range G n).trans (fire (fun x => f x.val))
    cases e : active i <;> simp [e,zero]
  let i0 : Fin k := ⟨0,hk⟩
  refine ⟨n,A,D,tally (word i0),⟨(⟨0,hn⟩,c0),?_⟩,?_,fun c => ⟨v c.1.val,fun i => term i c⟩⟩
  · change (signs c0:ZMod p)*step (v 0)≠0
    simpa [hsign] using hnz (v 0)
  · intro i z
    let f (w : ZMod p) : ℤ := if w=z then 1 else 0
    have eq := (same f i).trans (same f i0).symm
    change tally (word i) z=tally (word i0) z
    unfold tally; apply Int.ofNat_inj.mp
    push_cast; simpa [f] using eq

end LTS142.DigitCeiling
