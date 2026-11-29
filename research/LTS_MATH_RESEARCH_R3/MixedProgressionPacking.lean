import ChartThreshold
namespace LTS142.Crossings
open Finset LTS142.Gap LTS142.Rulers

def edge (k x d : ℕ) := (range k).image (fun i => x+i*d)
def packing (k : ℕ) (A : Finset ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ e∈F, e⊆A ∧ ∃ x d : ℕ, 0<d ∧ e=edge k x d) ∧
  ∀ e∈F, ∀ f∈F, e≠f → Disjoint e f

theorem edge_card {k x d : ℕ} (hd : 0<d) : (edge k x d).card=k := by
  rw [edge,card_image_of_injective,card_range]
  intro i j eq; exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel eq)

theorem contains_edge {k : ℕ} (hk : 2≤k) (S : Finset ℕ) :
    ¬(S:Set ℕ).IsAPOfLengthFree k ↔ ∃ x d : ℕ, 0<d ∧ edge k x d⊆S := by
  rw [Erdos142Ambient.official_free_iff _ _ hk]
  push Not; constructor
  · rintro ⟨x,d,hd,h⟩; refine ⟨x,d,hd,?_⟩
    intro y hy; obtain ⟨i,hi,rfl⟩:=mem_image.mp hy; exact h i (mem_range.mp hi)
  rintro ⟨x,d,hd,h⟩; exact ⟨x,d,hd,fun i hi => h (mem_image_of_mem _ (mem_range.mpr hi))⟩

theorem packing_bound {k X : ℕ} (hk : 2≤k) (S : Finset ℕ) (sub : S⊆Icc 1 X) :
    ∃ F : Finset (Finset ℕ), packing k S F ∧ S.card≤extrem k X+k*F.card := by
  classical
  by_cases free : (S:Set ℕ).IsAPOfLengthFree k
  · exact ⟨∅,by simp [packing],by simpa using length_cap sub free⟩
  obtain ⟨x,d,hd,he⟩:=(contains_edge hk S).mp free
  let e := edge k x d
  let B := S\e
  have size : e.card=k := edge_card hd
  have cnt : B.card+e.card=S.card := card_sdiff_add_card_eq_card he
  have fewer : B.card<S.card := by omega
  have bs : B⊆S := sdiff_subset
  obtain ⟨G,⟨edges,sep⟩,bound⟩:=packing_bound hk B (bs.trans sub)
  have dis (f : Finset ℕ) (mem : f∈G) : Disjoint e f := by
    apply disjoint_left.mpr; intro n hn hf; exact (mem_sdiff.mp ((edges f mem).1 hf)).2 hn
  have insertable : e∉G := by
    intro heG; have zz := disjoint_self.mp (dis e heG)
    change e=∅ at zz; rw [zz,card_empty] at size; omega
  refine ⟨insert e G,⟨?_,?_⟩,?_⟩
  · intro f hf; rcases mem_insert.mp hf with rfl|mem
    · exact ⟨he,x,d,hd,rfl⟩
    · exact ⟨(edges f mem).1.trans bs,(edges f mem).2⟩
  · intro f hf z hz ne; rcases mem_insert.mp hf with rfl|fm <;> rcases mem_insert.mp hz with rfl|zm
    · exact (ne rfl).elim
    · exact dis _ zm
    · exact (dis _ fm).symm
    · exact sep _ fm _ zm ne
  · rw [card_insert_of_notMem insertable,Nat.mul_succ]; omega
termination_by S.card

theorem packing_hits {k : ℕ} (hk : 2≤k) {S A : Finset ℕ} (inside : A⊆S) (free : (A:Set ℕ).IsAPOfLengthFree k)
    {F : Finset (Finset ℕ)} (pack : packing k S F) : F.card≤S.card-A.card := by
  classical
  have hit (e : Finset ℕ) (he : e∈F) : ∃ z∈e, z∈S\A := by
    obtain ⟨sub,x,d,hd,rfl⟩:=pack.1 e he
    have miss : ¬edge k x d⊆A := fun small => (contains_edge hk A).mpr ⟨x,d,hd,small⟩ free
    obtain ⟨n,hn,out⟩:=not_subset.mp miss
    exact ⟨n,hn,mem_sdiff.mpr ⟨sub hn,out⟩⟩
  let pick (e : Finset ℕ) := if h : e∈F then (hit e h).choose else 0
  have fact (e : Finset ℕ) (he : e∈F) : pick e∈e ∧ pick e∈S\A := by
    simpa [pick,he] using (hit e he).choose_spec
  rw [←card_sdiff_of_subset inside]
  apply card_le_card_of_injOn pick (fun e he => (fact e he).2)
  intro e he f hf eq; by_contra ne
  exact (disjoint_left.mp (pack.2 e he f hf ne)) (fact e he).1 (eq ▸ (fact f hf).1)
end LTS142.Crossings
