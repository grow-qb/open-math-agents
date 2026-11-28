import PeriodicRuler
import Mathlib.Data.ZMod.Basic

namespace LTS142.Rulers

/-- Disjoint residues, respectively {24,29,34,45,46,56,62,72,73,78}
and {0,3,4,5,7,18,22,26,27,57,59,63,69,77}. -/
def seedColor (x : ZMod 79) : Option ℤ :=
  if (316403238201449544417280:ℕ).testBit x.val then some 0
  else if (151715967210164792328377:ℕ).testBit x.val then some 1 else none

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem seed_four : ∀ a d : ZMod 79, (seedColor a).isSome →
    (seedColor (a+d)).isSome → (seedColor (a+2*d)).isSome →
    (seedColor (a+3*d)).isSome → d=0 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem seed_pairs : ∀ t : ZMod 79, ∃ a : ZMod 79,
    seedColor a=some 0 ∧ seedColor (t-a)=some 1 := by decide

def seed : Ruler 79 where
  color x := seedColor x
  periodic x k := by
    push_cast
    rw [show (79:ZMod 79)=0 from ZMod.natCast_self 79]
    simp
  rigid x d h := by
    have at0 := h 0
    have at1 := h 1
    have at2 := h 2
    have at3 := h 3
    change (seedColor ((x+0*d:ℤ):ZMod 79)).isSome at at0
    change (seedColor ((x+1*d:ℤ):ZMod 79)).isSome at at1
    change (seedColor ((x+2*d:ℤ):ZMod 79)).isSome at at2
    change (seedColor ((x+3*d:ℤ):ZMod 79)).isSome at at3
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd d 79).mp
    apply seed_four (x:ZMod 79) (d:ZMod 79)
    · simpa using at0
    · simpa using at1
    · simpa using at2
    · simpa using at3

theorem seed_mixed : Mixed seed := by
  intro t
  obtain ⟨a,ha,hb⟩ := seed_pairs t
  have hcast : ((a.val:ℤ):ZMod 79)=a := by simp
  refine ⟨a.val,t-a.val,by omega,?_,?_⟩
  · change seedColor ((a.val:ℤ):ZMod 79)=some 0
    rw [hcast]; exact ha
  · change seedColor ((t-(a.val:ℤ):ℤ):ZMod 79)=some 1
    rw [Int.cast_sub,hcast]; exact hb

theorem many_rulers (n : ℕ) : ∃ A : Ruler (6241^(n+1)), Basis A (2^(n+1)) :=
  power_colors (P:=79*79) (by decide) (by decide) _ (two_colors (by decide) seed seed_mixed) n

end LTS142.Rulers
