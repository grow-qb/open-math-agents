import MinorTail
import Mathlib.Combinatorics.Additive.Dissociation

namespace Erdos142Ambient
open Finset Erdos142Window
variable {p : ℕ}

theorem signed_sum_word (G : Finset (ZMod p)) (e : ZMod p → ℤ)
    (he : ∀ a, e a = -1 ∨ e a = 0 ∨ e a = 1) :
    InSpan G G.card (∑ a∈G, e a • a) := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp,by simp⟩
  | @insert a G ha ih =>
    obtain ⟨w,hw,hl,hg⟩ := ih
    have hsub (x) (hx : x∈w) : x∈insert a G ∨ -x∈insert a G :=
      (hg x hx).imp (mem_insert_of_mem) (mem_insert_of_mem)
    rw [sum_insert ha,card_insert_of_notMem ha]
    rcases he a with h|h|h
    · refine ⟨(-a)::w,by simp [h,hw],by simp; omega,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with hh|hh
      · subst x; simp
      · exact hsub x hh
    · exact ⟨w,by simp [h,hw],by omega,hsub⟩
    · refine ⟨a::w,by simp [h,hw],by simp; omega,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with hh|hh
      · subst x; simp
      · exact hsub x hh

theorem addSpan_word [NeZero p] {G : Finset (ZMod p)} {j : ZMod p} (hj : j∈G.addSpan) {R : ℕ}
    (hR : G.card≤R) : InSpan G R j := by
  obtain ⟨e,he,rfl⟩ := mem_addSpan.mp hj
  obtain ⟨w,hw,hl,hg⟩ := signed_sum_word G e he
  exact ⟨w,hw,hl.trans hR,hg⟩

/-- A dissociated family of noise-scale coefficients outside all the
prescribed rational arcs. Its distinct subset sums cannot collide. -/
theorem dissociated_large_minor [NeZero p] {S : Finset ℕ} {N D K r : ℕ} (hp : p.Prime)
    (hS : S⊆Icc 1 N) (hfree : NoProgression S K) (hn : S.Nonempty) (hK : 0<K)
    (hr : 0<r) (hD : 2≤D) (hNp : 2*N<p)
    (hsize : 100*K*(stride D*(64*(K*r))^r)*D^4≤N) :
    ∃ H⊆largeMinor S N D K p, AddDissociated (H:Set (ZMod p)) ∧ r<H.card := by
  classical
  by_contra! h
  obtain ⟨G,_,hG,hcover⟩ := exists_subset_addSpan_card_le_of_forall_addDissociated h
  have hpow := Nat.pow_le_pow_right (n:=64*(K*r)) (by positivity) hG
  have hb := (Nat.mul_le_mul_right (D^4) (Nat.mul_le_mul_left (100*K) (Nat.mul_le_mul_left (stride D) hpow))).trans hsize
  obtain ⟨j,hj,hout⟩ := escape_large_minor hp hS hfree hn hK hr hD hNp G hb
  exact hout (addSpan_word (hcover hj) hG)

end Erdos142Ambient
