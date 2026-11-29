import BoundaryClassification
import SeparatedGraft

namespace LTS142.Boundary
open Finset

def MaxFourIn (n : ℕ) (A : ℕ → Prop) := NoThree A ∧ Between A (some n) ∧
  ∀ x<n, ¬A x → ∃ a d : ℕ, 0<d ∧ ∀ i : Fin 4, a+i.val*d=x ∨ A (a+i.val*d)

/-- In a three-free set, adding a point can only create a four-term
progression with the new point in one of the two internal positions. -/
theorem saturation_iff {n : ℕ} {A : ℕ → Prop} : Saturated n A ↔ MaxFourIn n A := by
  constructor
  · rintro ⟨hb,hf,hp⟩
    refine ⟨hf,hb,?_⟩; intro x hx ha
    rcases hp x hx with h|⟨d,hd,hu,hl,hr,he⟩|⟨d,hd,hu,hl,hr,he⟩
    · exact False.elim (ha h)
    · refine ⟨x-d,d,hd,?_⟩; intro i; fin_cases i
      · right; simpa using hl
      · left; change x-d+1*d=x; omega
      · right; change A (x-d+2*d); rwa [show x-d+2*d=x+d by omega]
      · right; change A (x-d+3*d); rwa [show x-d+3*d=x+2*d by omega]
    · refine ⟨x-2*d,d,hd,?_⟩; intro i; fin_cases i
      · right; simpa using he
      · right; change A (x-2*d+1*d); rwa [show x-2*d+1*d=x-d by omega]
      · left; change x-2*d+2*d=x; omega
      · right; change A (x-2*d+3*d); rwa [show x-2*d+3*d=x+d by omega]
  · rintro ⟨hf,hb,hm⟩
    refine ⟨hb,hf,?_⟩; intro x hx
    by_contra h
    obtain ⟨a,d,hd,hh⟩ := hm x hx (fun ha => h (Or.inl ha))
    exact can_insert hf h a d hd hh

theorem maximal_four_catalog {n : ℕ} (hn : 0<n) {A : ℕ → Prop} :
    MaxFourIn n A ↔ n≤53 ∧ ∃ s∈boundaryCatalog n, ∀ x, A x ↔ x∈s :=
  saturation_iff.symm.trans (all_traces hn)

theorem shift_no_three {S : Finset ℕ} (hf : (S:Set ℕ).IsAPOfLengthFree (3:ℕ)) :
    NoThree (fun u : ℕ => u+1∈S) := by
  intro a d hd h0 h1 h2
  apply (Erdos142Ambient.official_free_iff _ 3 (by decide)).mp hf (a+1) d hd
  intro i hi; interval_cases i
  · simpa using h0
  · change a+1+1*d∈S; rw [show a+1+1*d=a+d+1 by omega]; exact h1
  · change a+1+2*d∈S; rw [show a+1+2*d=a+2*d+1 by omega]; exact h2

theorem visible_insert {n x : ℕ} {S : Finset ℕ} (hs : S⊆Icc 1 n)
    (hf : (S:Set ℕ).IsAPOfLengthFree (3:ℕ)) (ho : ¬Protected (fun u : ℕ => u+1∈S) x) :
    (↑(insert (x+1) S):Set ℕ).IsAPOfLengthFree (4:ℕ) := by
  apply (Erdos142Ambient.official_free_iff _ 4 (by decide)).mpr
  intro a d hd hall
  have h0 : a∈insert (x+1) S := by simpa using hall 0 (by decide)
  have ha : 0<a := by
    rcases mem_insert.mp h0 with rfl|h
    · omega
    · exact (mem_Icc.mp (hs h)).1
  apply can_insert (shift_no_three hf) ho (a-1) d hd
  intro i; rcases mem_insert.mp (hall i.val i.isLt) with he|h
  · left; omega
  · right
    change a-1+i.val*d+1∈S
    rwa [show a-1+i.val*d+1=a+i.val*d by omega]

theorem equality_forces_trace {n : ℕ} {S : Finset ℕ} (hs : S⊆Icc 1 n)
    (hf : (S:Set ℕ).IsAPOfLengthFree (3:ℕ)) (hmax : Set.IsAPOfLengthFree.maxCard 4 n≤S.card) :
    Saturated n (fun u : ℕ => u+1∈S) := by
  refine ⟨fun u hu => by have := (mem_Icc.mp (hs hu)).2; omega,shift_no_three hf,?_⟩
  intro x hx; by_contra h
  have hy : x+1∉S := fun he => h (Or.inl he)
  have sub := insert_subset (s:=S) (mem_Icc.mpr ⟨show 1≤x+1 by omega,show x+1≤n by omega⟩) hs
  have cap := LTS142.Rulers.four_cap sub (visible_insert hs hf h)
  rw [card_insert_of_notMem hy] at cap; omega

end LTS142.Boundary
