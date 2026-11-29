import MinimizerSparsity
import MinimizerExtraction

namespace LTS142.Minimizers
open Finset

theorem free_count_zero {N : ℕ} {S : Finset ℕ} (hf : ThreeAPFree (S : Set ℕ)) : AP N S=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨a,d⟩ h
  obtain ⟨ha,hd,hm,hl⟩ := ap_mem.mp h
  have e := hf ha hm hl (by omega)
  omega

theorem minimizer_controls_roth {N : ℕ} {A S : Finset ℕ} (hs : S⊆A) (hN : ∀ x∈S, x≤N) (ne : S.Nonempty)
    (H : ∀ T ⊆ A, T.Nonempty → (S.card+(AP N S).card)*T.card^3≤(T.card+(AP N T).card)*S.card^3) :
    addRothNumber A≤S.card ∧ S.card≤26*addRothNumber S ∧ (AP N S).card≤96*S.card := by
  have ht := sparse_minimizer hs ne H
  refine ⟨?_,extraction_twenty_six hN ht,ht⟩
  obtain ⟨B,hBA,hc,hf⟩ := addRothNumber_spec A
  by_cases bn : B.Nonempty
  · have m := H B hBA bn
    rw [free_count_zero hf,card_empty,add_zero] at m
    rw [←hc]
    by_contra! lt
    have sb : S.card≤S.card+(AP N S).card := Nat.le_add_right _ _
    have s0 := card_pos.mpr ne
    have key : S.card*B.card^3≤B.card*S.card^3 := (Nat.mul_le_mul_right _ sb).trans m
    have a : S.card^2<B.card^2 := Nat.pow_lt_pow_left lt (by decide)
    have pos : 0<S.card*B.card := Nat.mul_pos s0 (card_pos.mpr bn)
    have b := Nat.mul_lt_mul_of_pos_left a pos
    nlinarith only [key,b]
  · have emp := not_nonempty_iff_eq_empty.mp bn; simp [←hc,emp]

theorem transfer_small {N K : ℕ} {A S : Finset ℕ} (hs : S⊆A) (hN : ∀ x∈S, x≤N) (ne : S.Nonempty)
    (H : ∀ T ⊆ A, T.Nonempty → (S.card+(AP N S).card)*T.card^3≤(T.card+(AP N T).card)*S.card^3)
    (size : A.card^3≤K*N*S.card^2) :
    ∃ U ⊆ S, U.Nonempty ∧ ThreeAPFree (U : Set ℕ) ∧ A.card^3≤(676*K)*N*U.card^2 := by
  obtain ⟨_,h,_⟩ := minimizer_controls_roth hs hN ne H
  obtain ⟨U,hu,hc,hf⟩ := addRothNumber_spec S
  rw [←hc] at h
  have un : U.Nonempty := card_pos.mp (by have sn:=card_pos.mpr ne; omega)
  refine ⟨U,hu,un,hf,size.trans (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)) ?_)⟩
  apply le_of_eq; ring

theorem transfer_large {N K : ℕ} {A S : Finset ℕ} (hs : S⊆A) (ne : S.Nonempty)
    (H : ∀ T ⊆ A, T.Nonempty → (S.card+(AP N S).card)*T.card^3≤(T.card+(AP N T).card)*S.card^3)
    (size : A.card^3≤K*N*S.card^2) :
    A.card^3*(S.card+(AP N S).card)≤(97*K)*N*S.card^3 := by
  have ht := sparse_minimizer hs ne H
  have h := Nat.mul_le_mul size (Nat.add_le_add_left ht S.card)
  convert h using 1 <;> ring
end LTS142.Minimizers
