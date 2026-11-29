import BalancedConjecture
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pigeonhole

namespace LTS142.DigitCeiling
open Finset
variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D]

def Centered (F : I → D → ℤ) := ∀ i, ∑ x, F i x=0

def jump (v : I → D) (i : I) (x : D) : ℤ :=
  (if x=v i then (Fintype.card D:ℤ) else 0)-1

def nextTable (F : I → D → ℤ) (v : I → D) (i : I) (x : D) := F i x+jump v i x

def potential (F : I → D → ℤ) := ∑ i, ∑ x, (F i x)^2

omit [Fintype I] in
theorem next_centered {F : I → D → ℤ} (h : Centered F) (v : I → D) : Centered (nextTable F v) := by
  intro i
  simp [nextTable,jump,sum_add_distrib,sum_sub_distrib,h i]

omit [DecidableEq D] in
theorem cell_sq_le (F : I → D → ℤ) (i : I) (x : D) : (F i x)^2≤potential F := by
  classical
  exact (single_le_sum (f:=fun y => (F i y)^2) (fun _ _ => sq_nonneg _) (mem_univ x)).trans
    (single_le_sum (f:=fun j => ∑ y, (F j y)^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))

/-- A uniformly bounded discrepancy walk on integer tables contains a
positive cycle. Every digit occurs equally often in each position along it. -/
theorem balanced_from_descent (valid : (I → D) → Prop) (L : ℤ) (hl : 0≤L)
    (step : ∀ F : I → D → ℤ, Centered F → ∃ v, valid v ∧
      (potential (nextTable F v)≤potential F ∨ potential (nextTable F v)≤L)) :
    ∃ (n : ℕ) (v : ℕ → I → D), 0<n ∧ (∀ j<n, valid (v j)) ∧
      ∀ i x, Fintype.card D*((range n).filter (fun j => v j i=x)).card=n := by
  classical
  let S := {F : I → D → ℤ // Centered F}
  let pick (w : S) := (step w.val w.property).choose
  have good (w : S) := (step w.val w.property).choose_spec
  let advance (w : S) : S := ⟨nextTable w.val (pick w),next_centered w.property _⟩
  let start : S := ⟨fun _ _ => 0,by simp [Centered]⟩
  let path : ℕ → S := Nat.rec start (fun _ w => advance w)
  have visit : ∀ t, potential (path t).val≤L := by
    intro t; induction t with
    | zero => simpa [path,start,potential] using hl
    | succ t ih =>
      rcases (good (path t)).2 with h|h
      · exact h.trans ih
      · exact h
  let label (t : ℕ) (i : I) (x : D) : ↑(Icc (-(L+1)) (L+1)) := ⟨(path t).val i x,by
    have h := (cell_sq_le (path t).val i x).trans (visit t)
    apply mem_Icc.mpr
    constructor <;> nlinarith only [h,sq_nonneg ((path t).val i x+1),sq_nonneg ((path t).val i x-1),
      Int.le_self_sq ((path t).val i x),Int.le_self_sq (-(path t).val i x)]⟩
  obtain ⟨a,b,hab,he⟩ := Finite.exists_ne_map_eq_of_infinite label
  have rep {u w : ℕ} (h : label u=label w) : (path u).val=(path w).val := by
    funext i x; exact congrArg Subtype.val (congrFun (congrFun h i) x)
  obtain ⟨a,b,hab,he⟩ : ∃ a b : ℕ, a<b ∧ (path a).val=(path b).val := by
    rcases lt_or_gt_of_ne hab with h|h
    · exact ⟨a,b,h,rep he⟩
    · exact ⟨b,a,h,rep he.symm⟩
  let v (j : ℕ) := pick (path (a+j))
  have acc (n : ℕ) (i : I) (x : D) :
      (path (a+n)).val i x=(path a).val i x+
        (Fintype.card D:ℤ)*(((range n).filter (fun j => v j i=x)).card:ℤ)-(n:ℤ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      change nextTable (path (a+n)).val (v n) i x=_
      rw [nextTable,ih,range_add_one]
      by_cases h : v n i=x
      · simp [filter_insert,h,jump,Nat.cast_add] <;> ring
      · simp [filter_insert,h,Ne.symm h,jump] <;> ring
  refine ⟨b-a,v,by omega,fun j _ => (good (path (a+j))).1,?_⟩
  intro i x
  have e := acc (b-a) i x
  rw [show a+(b-a)=b by omega,←he] at e
  exact_mod_cast (show (Fintype.card D:ℤ)*(((range (b-a)).filter (fun j => v j i=x)).card:ℤ)=
    ((b-a:ℕ):ℤ) by omega)

end LTS142.DigitCeiling
