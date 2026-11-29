import SymmetricCeilings
import Mathlib.Tactic.DeriveFintype

namespace LTS142.ExtensionGraph

structure Row (n : ℕ) where
  head : Fin n
  tail : Fin n
  tag : Fin 3
  deriving DecidableEq, Fintype

def weight {n : ℕ} (r : Row n) : ℤ := (r.tag.val:ℤ)+1
def atom {n : ℕ} (i j : Fin n) : ℤ := if i=j then 1 else 0
def coord {n : ℕ} (r : Row n) (j : Fin n) : ℤ :=
  weight r*atom r.head j+(1-weight r)*atom r.tail j

def Allowed {n : ℕ} (E : Fin n → Fin n → Prop) (C : Fin n → Prop) (r : Row n) : Prop :=
  (weight r=1 ∧ r.tail=r.head ∧ C r.head) ∨
  ((weight r=2 ∨ weight r=3) ∧ r.tail<r.head ∧ E r.tail r.head)

def layer {n : ℕ} (r : Row n) (j : Fin n) : ℤ := if r.head=j then weight r else 0

theorem weight_bounds {n : ℕ} (r : Row n) : 1≤weight r ∧ weight r≤3 := by
  have h := r.tag.isLt; unfold weight; omega

theorem head_value {n : ℕ} {E C} {r : Row n} (h : Allowed E C r) :
    coord r r.head=weight r := by
  rcases h with ⟨hw,_,_⟩|⟨_,ht,_⟩
  · simp [coord,atom,hw]
  · simp [coord,atom,ne_of_lt ht]

theorem top_value {n : ℕ} {E C} {r : Row n} (h : Allowed E C r) {j : Fin n} (hj : r.head≤j) :
    coord r j=layer r j := by
  by_cases e : r.head=j
  · subst j; simp [head_value h,layer]
  · have ht : r.tail≤r.head := by rcases h with ⟨_,v,_⟩|⟨_,v,_⟩ <;> omega
    have hn : r.tail≠j := ne_of_lt (lt_of_le_of_lt ht (lt_of_le_of_ne hj e))
    simp [layer,coord,atom,e,hn]

theorem layer_bounds {n : ℕ} (r : Row n) (j : Fin n) : 0≤layer r j ∧ layer r j≤3 := by
  have := weight_bounds r; unfold layer; split <;> omega

theorem nonzero_layer {n : ℕ} {r : Row n} {j : Fin n} (h : layer r j≠0) :
    r.head=j ∧ weight r=layer r j := by
  by_cases he : r.head=j
  · exact ⟨he,by simp [layer,he]⟩
  · simp [layer,he] at h

theorem one_of_atom {n : ℕ} {E C} {r : Row n} (h : Allowed E C r) {i : Fin n}
    (e : ∀ z, coord r z=atom i z) : C i := by
  have eq := (head_value h).symm.trans (e r.head)
  have hw := weight_bounds r
  by_cases he : i=r.head
  · rw [he] at eq ⊢; simp [atom] at eq
    rcases h with ⟨_,_,hc⟩|⟨hh,_,_⟩
    · exact hc
    · omega
  · simp [atom,he] at eq; omega

theorem fixed_level_mid {n : ℕ} {a b c : Row n} (hab : a.head=b.head) (hcb : c.head=b.head)
    (wa : weight a=weight b) (wc : weight c=weight b)
    (mid : ∀ j, coord a j+coord c j=2*coord b j) : coord a=coord b := by
  by_cases h : weight b=1
  · funext j; simp [coord,hab,wa,h]
  · have k := weight_bounds b
    have v := mid b.tail
    unfold coord at v; rw [hab,hcb,wa,wc] at v
    have e : a.tail=b.tail := by
      by_contra ha
      by_cases hc : c.tail=b.tail <;> simp [atom,ha,hc] at v <;> omega
    funext j; simp [coord,hab,wa,e]

theorem edge_from_layers {n : ℕ} {E C} {a b c : Row n}
    (ha : Allowed E C a) (hb : Allowed E C b) (hc : Allowed E C c)
    {j : Fin n} (lb : layer b j=1) (lc : layer c j=2)
    (mid : ∀ z, coord a z+coord c z=2*coord b z) :
    ∃ i j, E i j ∧ C i ∧ C j := by
  obtain ⟨bh,bw⟩ := nonzero_layer (r:=b) (j:=j) (by omega)
  obtain ⟨ch,cw⟩ := nonzero_layer (r:=c) (j:=j) (by omega)
  have b1 : weight b=1 := bw.trans lb
  have c2 : weight c=2 := cw.trans lc
  have member : C j := by rcases hb with ⟨_,_,v⟩|⟨v,_,_⟩; exact bh ▸ v; omega
  have rel : E c.tail j := by rcases hc with ⟨v,_,_⟩|⟨_,_,v⟩; omega; exact ch ▸ v
  refine ⟨c.tail,j,rel,one_of_atom ha ?_,member⟩
  intro z
  have eq := mid z
  simp only [coord,b1,c2,bh,ch] at eq
  unfold coord; linarith only [eq]

end LTS142.ExtensionGraph
