import HalfDigitCapacity

namespace LTS142.DigitCeiling
open Finset

theorem witness_reindex {p k : ℕ} [Fact p.Prime] {C : Type*} [Fintype C]
    (D : Finset (ZMod p)) (a d : C → ZMod p) (nz : ∃ c, d c≠0) (T : ZMod p → ℕ)
    (counts : ∀ (i : Fin k) z, tally (fun c => a c+(i.val:ZMod p)*d c) z=T z)
    (inside : ∀ (i : Fin k) c, a c+(i.val:ZMod p)*d c∈D) : Witness k D := by
  classical
  let e := (Fintype.equivFin C).symm
  obtain ⟨c,hc⟩ := nz
  refine ⟨Fintype.card C,a ∘ e,d ∘ e,T,⟨e.symm c,by simpa using hc⟩,?_,fun i j => inside i (e j)⟩
  intro i z; exact (tally_reindex e (fun c => a c+(i.val:ZMod p)*d c) z).trans (counts i z)

/-- Reversing every row makes the two outer marginals equal, and likewise
the two inner marginals. A zero signed incidence vector equates the pairs. -/
theorem cycle_witness {p : ℕ} [Fact p.Prime] {C : Type*} [Fintype C]
    (D : Finset (ZMod p)) (a d : C → ZMod p) (nz : ∃ c, d c≠0)
    (inside : ∀ (i : Fin 4) c, a c+(i.val:ZMod p)*d c∈D)
    (balanced : ∀ f : ZMod p → ℤ,
      ∑ c, (f (a c)+f (a c+3*d c)-f (a c+d c)-f (a c+2*d c))=0) : Witness 4 D := by
  classical
  let A (u : C ⊕ C) := Sum.elim a (fun c => a c+3*d c) u
  let H (u : C ⊕ C) := Sum.elim d (fun c => -d c) u
  let word (i : Fin 4) (u : C ⊕ C) := A u+(i.val:ZMod p)*H u
  have rev (i : Fin 4) (c : C) : word i (Sum.inr c)=a c+((3-i.val:ℕ):ZMod p)*d c := by
    have le : i.val≤3 := by omega
    dsimp [word,A,H]; rw [Nat.cast_sub le]; push_cast; ring
  have total (f : ZMod p → ℤ) (i : Fin 4) :
      ∑ u, f (word i u)=(∑ c, f (a c))+(∑ c, f (a c+3*d c)) := by
    rw [Fintype.sum_sum_type]
    have b := balanced f
    simp only [sum_sub_distrib,sum_add_distrib] at b
    simp_rw [rev]
    have forward (c : C) : word i (Sum.inl c)=a c+(i.val:ZMod p)*d c := rfl
    simp_rw [forward]
    fin_cases i <;> norm_num <;> omega
  have equal (i : Fin 4) (z : ZMod p) : tally (word i) z=tally (word 0) z := by
    let f (w : ZMod p) : ℤ := if w=z then 1 else 0
    have h := (total f i).trans (total f 0).symm
    unfold tally; apply Int.ofNat_inj.mp; push_cast; simpa [f] using h
  obtain ⟨c,hc⟩ := nz
  apply witness_reindex D A H ⟨Sum.inl c,hc⟩ (tally (word 0)) equal
  intro i u; cases u with
  | inl c => exact inside i c
  | inr c =>
    change word i (Sum.inr c)∈D; rw [rev]
    exact inside ⟨3-i.val,by omega⟩ c

theorem separator_four {p : ℕ} [Fact p.Prime] (D : Finset (ZMod p)) (f : ZMod p → ℤ)
    (h : ∀ a d : ZMod p, d≠0 → a∈D → a+d∈D → a+2*d∈D → a+3*d∈D →
      f (a+d)+f (a+2*d)<f a+f (a+3*d)) : ¬Witness 4 D := by
  apply no_witness_of_potential D curvature4 (by norm_num [curvature4,Fin.sum_univ_succ]) f
  intro a d hd all
  have pos := h a d hd (by simpa using all 0) (by simpa using all 1) (by simpa using all 2) (by simpa using all 3)
  norm_num [curvature4,Fin.sum_univ_succ]
  omega

end LTS142.DigitCeiling
