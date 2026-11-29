import CenteredStencils

namespace LTS142.DigitCeiling
open Finset

/-- A union bound for a finite list of dilations of a single direction. -/
theorem local_step {p h : ℕ} [Fact p.Prime] (D : Finset (ZMod p))
    (u : Fin h → ZMod p) (hn : ∀ i, u i≠0) (x : ZMod p)
    (room : h*Dᶜ.card+1<p) : ∃ d : ZMod p, d≠0 ∧ ∀ i, x+u i*d∈D := by
  classical
  let bad (i : Fin h) := univ.filter (fun d : ZMod p => x+u i*d∉D)
  have bound (i : Fin h) : (bad i).card≤Dᶜ.card := by
    apply card_le_card_of_injOn (fun d => x+u i*d)
    · intro d hd; exact mem_compl.mpr (mem_filter.mp hd).2
    · intro a _ b _ he; exact mul_left_cancel₀ (hn i) (add_left_cancel he)
  let V := univ.biUnion bad
  have sizes : V.card≤h*Dᶜ.card := by
    apply card_biUnion_le.trans
    exact (sum_le_sum (s:=univ) (fun (i : Fin h) _ => bound i)).trans_eq (by simp)
  have small : (insert 0 V).card<p := by have := card_insert_le 0 V; omega
  have ex : (insert 0 V)ᶜ.Nonempty := by
    apply card_pos.mp; rw [card_compl,ZMod.card]; omega
  obtain ⟨d,hd⟩ := ex
  have hbad := mem_compl.mp hd
  refine ⟨d,fun e => hbad (e ▸ mem_insert_self _ _),?_⟩
  intro i; by_contra no
  exact hbad (mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,no⟩⟩))

def shifts3 : Fin 2 → ℤ := ![-1,1]
def shifts4 : Fin 4 → ℤ := ![-2,-1,1,2]

theorem two_ne_zero {p : ℕ} [Fact p.Prime] (hp : 2<p) : (2 : ZMod p)≠0 := by
  intro h
  have e := congrArg ZMod.val h
  change ((2:ℕ):ZMod p).val=(0:ZMod p).val at e
  rw [ZMod.val_natCast_of_lt hp,ZMod.val_zero] at e
  omega

theorem dirs3 {p : ℕ} [Fact p.Prime] (D : Finset (ZMod p))
    (room : 2*Dᶜ.card+1<p) (x : ZMod p) :
    ∃ d : ZMod p, d≠0 ∧ ∀ j : Fin 2, offset x d (shifts3 j)∈D := by
  exact local_step D (fun j => (shifts3 j:ZMod p)) (by intro j; fin_cases j <;> norm_num [shifts3]) x room

theorem dirs4 {p : ℕ} [Fact p.Prime] (hp : 2<p) (D : Finset (ZMod p))
    (room : 4*Dᶜ.card+1<p) (x : ZMod p) :
    ∃ d : ZMod p, d≠0 ∧ ∀ j : Fin 4, offset x d (shifts4 j)∈D := by
  exact local_step D (fun j => (shifts4 j:ZMod p)) (by
    intro j; fin_cases j <;> norm_num [shifts4,two_ne_zero hp]) x room

end LTS142.DigitCeiling
