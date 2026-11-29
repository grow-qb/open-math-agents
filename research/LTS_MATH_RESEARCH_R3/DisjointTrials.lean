import RadiusPacking
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace LTS142.Assignment
open Finset

/-- Disjoint ordered endpoint pairs in a finite index family. -/
structure Matching (E I : Type*) where
  left : E → I
  right : E → I
  left_inj : Function.Injective left
  right_inj : Function.Injective right
  separate : ∀ e f, left e≠right f

def readPair {E I Q : Type*} (M : Matching E I) (f : I → Q) (e : E) : Q×Q :=
  (f (M.left e),f (M.right e))

noncomputable def writePairs {E I Q : Type*} (M : Matching E I) (f : I → Q)
    (g : E → Q×Q) (i : I) : Q := by
  classical
  exact if h : ∃ e, M.left e=i then (g h.choose).1
    else if h : ∃ e, M.right e=i then (g h.choose).2 else f i

theorem write_left {E I Q : Type*} (M : Matching E I) (f : I → Q) (g : E → Q×Q) (e : E) :
    writePairs M f g (M.left e)=(g e).1 := by
  classical
  have h : ∃ j, M.left j=M.left e := ⟨e,rfl⟩
  rw [writePairs,dif_pos h, M.left_inj h.choose_spec]

theorem write_right {E I Q : Type*} (M : Matching E I) (f : I → Q) (g : E → Q×Q) (e : E) :
    writePairs M f g (M.right e)=(g e).2 := by
  classical
  have h : ¬∃ j, M.left j=M.right e := by rintro ⟨j,hj⟩; exact M.separate j e hj
  have h' : ∃ j, M.right j=M.right e := ⟨e,rfl⟩
  rw [writePairs,dif_neg h,dif_pos h',M.right_inj h'.choose_spec]

theorem read_write {E I Q : Type*} (M : Matching E I) (f : I → Q) (g : E → Q×Q) :
    readPair M (writePairs M f g)=g := by
  funext e
  simp [readPair,write_left,write_right]

theorem restore_pairs {E I Q : Type*} (M : Matching E I) (f : I → Q) (g : E → Q×Q) :
    writePairs M (writePairs M f g) (readPair M f)=f := by
  classical
  funext i
  by_cases hl : ∃ e, M.left e=i
  · obtain ⟨e,rfl⟩ := hl; rw [write_left]; rfl
  · by_cases hr : ∃ e, M.right e=i
    · obtain ⟨e,rfl⟩ := hr; rw [write_right]; rfl
    · simp [writePairs,hl,hr]

/-- Swap the original values at all matched pairs with an auxiliary
array. This exact bijection proves independence without a probability
library or any assumption about values outside the matching. -/
noncomputable def failingEquiv {E I Q : Type*} (M : Matching E I) (bad : E → Q×Q → Prop) :
    ({f : I → Q // ∀ e, bad e (readPair M f e)} × (E → Q×Q)) ≃
      ((I → Q) × ((e : E) → {v : Q×Q // bad e v})) where
  toFun z := (writePairs M z.1.val z.2,fun e => ⟨readPair M z.1.val e,z.1.property e⟩)
  invFun z := (⟨writePairs M z.1 (fun e => (z.2 e).val),by
    rw [read_write]; exact fun e => (z.2 e).property⟩,readPair M z.1)
  left_inv z := by
    apply Prod.ext
    · apply Subtype.ext; exact restore_pairs M _ _
    · exact read_write M _ _
  right_inv z := by
    apply Prod.ext
    · exact restore_pairs M z.1 (fun i => (z.2 i).val)
    · funext e; apply Subtype.ext
      exact congrFun (read_write M z.1 (fun i => (z.2 i).val)) e

theorem failure_count {E I Q : Type*} [Fintype E] [Fintype I] [Fintype Q] [DecidableEq I] [DecidableEq E]
    (M : Matching E I) (bad : E → Q×Q → Prop) [∀ e, DecidablePred (bad e)]
    [DecidablePred fun f : I → Q => ∀ e, bad e (readPair M f e)] (b : ℕ)
    (h : ∀ e, Fintype.card {v : Q×Q // bad e v}≤b) :
    Fintype.card {f : I → Q // ∀ e, bad e (readPair M f e)} *
      (Fintype.card Q*Fintype.card Q)^Fintype.card E≤
      Fintype.card (I → Q)*b^Fintype.card E := by
  classical
  have he := Fintype.card_congr (failingEquiv M bad)
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_pi] at he
  have hp := prod_le_prod' (s:=(univ : Finset E)) (g:=fun _ => b) (fun e _ => h e)
  simp only [prod_const,card_univ] at hp
  simpa only [Fintype.card_fun] using (le_of_eq he).trans (Nat.mul_le_mul_left _ hp)

/-- If the total union bound is smaller than the full population,
one assignment has an accepting pair for every requirement at once. -/
theorem simultaneous {W E I Q : Type*} [Fintype W] [Fintype E] [Fintype I] [Fintype Q]
    [Nonempty Q] (M : W → Matching E I) (bad : W → E → Q×Q → Prop)
    [∀ w e, DecidablePred (bad w e)] (b : ℕ)
    (hb : ∀ w e, Fintype.card {v : Q×Q // bad w e v}≤b)
    (hsmall : Fintype.card W*b^Fintype.card E<(Fintype.card Q*Fintype.card Q)^Fintype.card E) :
    ∃ f : I → Q, ∀ w, ∃ e, ¬bad w e (readPair (M w) f e) := by
  classical
  let B (w : W) := (univ : Finset (I → Q)).filter (fun f => ∀ e, bad w e (readPair (M w) f e))
  let q := Fintype.card Q*Fintype.card Q
  let m := Fintype.card E
  let n := Fintype.card (I → Q)
  have hn : 0<n := Fintype.card_pos
  have hfail (w : W) : (B w).card*q^m≤n*b^m := by
    have h := failure_count (M w) (bad w) b (hb w)
    simpa only [B,Fintype.card_subtype,q,m,n] using h
  by_contra! hall
  have hsub : (univ : Finset (I → Q))⊆univ.biUnion B := by
    intro f _
    obtain ⟨w,hw⟩ := hall f
    exact mem_biUnion.mpr ⟨w,mem_univ _,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  have hcount := (card_le_card hsub).trans (card_biUnion_le ..)
  have h₁ := Nat.mul_le_mul_right (q^m) hcount
  have h₂ := sum_le_sum (s:=(univ : Finset W)) fun w _ => hfail w
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at h₂
  rw [sum_mul] at h₁
  rw [card_univ] at h₁
  have h₃ := h₁.trans h₂
  change n*q^m≤Fintype.card W*(n*b^m) at h₃
  have h₄ := Nat.mul_lt_mul_of_pos_left hsmall hn
  dsimp only [q,m] at h₃
  nlinarith only [h₃,h₄]

end LTS142.Assignment
