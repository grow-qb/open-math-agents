import BalancedPotential
import Mathlib.Data.Int.Interval

namespace LTS142.DigitCeiling
open Finset

/-- Integer stationary flow for a pair of prescribed successors of every
vertex. Fire two chips and send one to each successor. The recurrent
part of the finite chip configuration sequence gives exact integer counts. -/
theorem stationary_firings {V : Type*} [Fintype V] [Nonempty V] (l r : V → V) :
    ∃ (n : ℕ) (x : ℕ → V), 0<n ∧ ∀ f : V → ℤ,
      (∑ j∈range n, (f (l (x j))+f (r (x j))-2*f (x j)))=0 := by
  classical
  let k : ℤ := Fintype.card V
  have hk : 0<k := by dsimp [k]; exact_mod_cast Fintype.card_pos (α:=V)
  let S := {w : V → ℤ // (∀ y, 0≤w y) ∧ ∑ y, w y=2*k}
  have ready (w : S) : ∃ y, 2≤w.val y := by
    by_contra! no
    have h := sum_le_sum (s:=univ) (g:=fun _ : V => (1:ℤ)) (fun y _ => (show w.val y≤1 by have := no y; omega))
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,w.property.2] at h
    change 2*k≤k at h; omega
  let pick (w : S) := (ready w).choose
  let fire (w : S) (y : V) := w.val y+(if y=l (pick w) then (1:ℤ) else 0)+
    (if y=r (pick w) then (1:ℤ) else 0)-(if y=pick w then (2:ℤ) else 0)
  have legal (w : S) : (∀ y, 0≤fire w y) ∧ ∑ y, fire w y=2*k := by
    constructor
    · intro y
      have h0 := w.property.1 y
      have hp : 2≤w.val (pick w) := (ready w).choose_spec
      dsimp [fire]
      by_cases e : y=pick w
      · rw [if_pos e]; rw [e] at h0 ⊢; split <;> split <;> omega
      · rw [if_neg e]; split <;> split <;> omega
    · simp [fire,sum_add_distrib,sum_sub_distrib,w.property.2]; ring
  let start : S := ⟨fun _ => 2,by simp [k,mul_comm]⟩
  let path : ℕ → S := Nat.rec start (fun _ w => ⟨fire w,legal w⟩)
  let label (j : ℕ) (y : V) : ↑(Icc 0 (2*k)) := ⟨(path j).val y,mem_Icc.mpr ⟨(path j).property.1 y,by
    have h := single_le_sum (s:=univ) (f:=(path j).val) (fun a _ => (path j).property.1 a) (mem_univ y)
    rwa [(path j).property.2] at h⟩⟩
  obtain ⟨u,w,uw,e⟩ := Finite.exists_ne_map_eq_of_infinite label
  have rep {u w : ℕ} (eq : label u=label w) : (path u).val=(path w).val := by
    funext y; exact congrArg Subtype.val (congrFun eq y)
  obtain ⟨a,b,ab,he⟩ : ∃ a b : ℕ, a<b ∧ (path a).val=(path b).val := by
    rcases lt_or_gt_of_ne uw with h|h
    · exact ⟨u,w,h,rep e⟩
    · exact ⟨w,u,h,rep e.symm⟩
  let x (j : ℕ) := pick (path (a+j))
  refine ⟨b-a,x,by omega,?_⟩
  intro f
  let moment (w : V → ℤ) := ∑ y, w y*f y
  have changeMoment (w : S) : moment (fire w)=moment w.val+
      (f (l (pick w))+f (r (pick w))-2*f (pick w)) := by
    simp [moment,fire,sub_mul,add_mul,ite_mul,sum_add_distrib,sum_sub_distrib]
    ring
  have cum (n : ℕ) : moment (path (a+n)).val=moment (path a).val+
      ∑ j∈range n, (f (l (x j))+f (r (x j))-2*f (x j)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      change moment (fire (path (a+n)))=_
      rw [changeMoment,ih,sum_range_succ]
      dsimp [x]; ring
  have h := cum (b-a)
  rw [show a+(b-a)=b by omega,←he] at h
  omega

end LTS142.DigitCeiling
