import DigitPersistence

namespace LTS142.DigitCeiling
open Finset

/-- A finite set of at most m occurrences can be recorded in m optional slots. -/
theorem record_set {V : Type*} (S : Finset V) {m : ℕ} (hs : S.card≤m) :
    ∃ g : Fin m → Option V, ∀ v, v∈S ↔ ∃ j, g j=some v := by
  classical
  let e : Fin S.card ≃ ↑S := (Fintype.equivFinOfCardEq (by simp)).symm
  let g (j : Fin m) : Option V := if h : j.val<S.card then some (e ⟨j.val,h⟩).val else none
  refine ⟨g,fun v => ⟨?_,?_⟩⟩
  · intro hv
    let j := e.symm ⟨v,hv⟩
    refine ⟨⟨j.val,j.isLt.trans_le hs⟩,?_⟩
    simp [g,j,(e.symm ⟨v,hv⟩).isLt]
  · rintro ⟨j,h⟩
    by_cases hj : j.val<S.card
    · simp [g,hj] at h; rw [←h]; exact (e ⟨j.val,hj⟩).property
    · simp [g,hj] at h

/-- Number of words in an arbitrary family in which at most h letters
can have frequency at least M. The loss multiplying h^n is polynomial in n. -/
theorem sparse_alphabet_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {n h M : ℕ} (hh : 0<h) (A : Finset (Fin n → V))
    (sparse : ∀ w∈A, (univ.filter (fun z => M≤tally w z)).card≤h) :
    A.card≤(Fintype.card V+1)^h * h^n * (n+1)^(M*Fintype.card V) := by
  classical
  let Code := (Fin h → Option V) × (Fin n → Fin h) × (V → Fin M → Option (Fin n))
  have represent (w : ↑A) : ∃ c : Code, ∀ i : Fin n,
      (c.1 (c.2.1 i)=some (w.val i) ∨ ∃ t, c.2.2 (w.val i) t=some i) ∧
      (∀ z t, c.2.2 z t=some i → w.val i=z) ∧
      ((∀ z t, c.2.2 z t≠some i) → c.1 (c.2.1 i)=some (w.val i)) := by
    let D := univ.filter (fun z => M≤tally w.val z)
    obtain ⟨book,hbook⟩ := record_set D (sparse w.val w.property)
    let positions (z : V) := (univ:Finset (Fin n)).filter (fun i => z∉D ∧ w.val i=z)
    have small (z : V) : (positions z).card≤M := by
      by_cases hz : z∈D
      · simp [positions,hz]
      · have less : tally w.val z<M := by simpa [D] using hz
        have eq : (positions z).card=tally w.val z := by simp [positions,hz,tally]
        omega
    choose mark hmark using fun z => record_set (positions z) (small z)
    let idx (i : Fin n) : Fin h := if hi : w.val i∈D then ((hbook _).mp hi).choose else ⟨0,hh⟩
    have bookgood (i : Fin n) (hi : w.val i∈D) : book (idx i)=some (w.val i) := by
      simpa only [idx,dif_pos hi] using ((hbook _).mp hi).choose_spec
    refine ⟨(book,idx,mark),?_⟩
    intro i; change (book (idx i)=some (w.val i) ∨ _) ∧ _ ∧ _
    have markgood (z : V) (t : Fin M) (hm : mark z t=some i) : w.val i=z :=
      (mem_filter.mp ((hmark z i).mpr ⟨t,hm⟩)).2.2
    have marked (hn : w.val i∉D) : ∃ t, mark (w.val i) t=some i :=
      (hmark _ _).mp (mem_filter.mpr ⟨mem_univ _,hn,rfl⟩)
    refine ⟨?_,markgood,?_⟩
    · by_cases hi : w.val i∈D
      · exact Or.inl (bookgood i hi)
      · exact Or.inr (marked hi)
    · intro never
      apply bookgood; by_contra hn
      obtain ⟨t,ht⟩ := marked hn
      exact never _ _ ht
  choose code spec using represent
  have inj : Function.Injective code := by
    intro u v eq; apply Subtype.ext; funext i
    have su := spec u i; have sv := spec v i
    rw [eq] at su
    by_cases hit : ∃ z t, (code v).2.2 z t=some i
    · obtain ⟨z,t,ht⟩ := hit; exact (su.2.1 z t ht).trans (sv.2.1 z t ht).symm
    · push_neg at hit; exact Option.some.inj ((su.2.2 hit).symm.trans (sv.2.2 hit))
  have hc := Fintype.card_le_of_injective code inj
  simpa [Code,Fintype.card_fun,pow_mul,mul_assoc] using hc

end LTS142.DigitCeiling
