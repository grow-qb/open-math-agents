import SymmetricCapacity

namespace LTS142.DigitCeiling
open Finset

def halfDigit (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  univ.filter (fun z => z.val<(p+1)/2)

theorem half_card {p : ℕ} [NeZero p] : (halfDigit p).card=(p+1)/2 := by
  classical
  rw [←card_range ((p+1)/2)]
  apply card_bij (fun x _ => x.val)
  · intro x hx; exact mem_range.mpr (mem_filter.mp hx).2
  · intro a _ b _ h; exact ZMod.val_injective p h
  · intro j hj
    have lt := mem_range.mp hj
    have jl : j<p := by omega
    exact ⟨(j:ZMod p),mem_filter.mpr ⟨mem_univ _,by rwa [ZMod.val_natCast_of_lt jl]⟩,ZMod.val_natCast_of_lt jl⟩

def curvature3 : Fin 3 → ℤ := ![1,-2,1]
def curvature4 : Fin 4 → ℤ := ![1,-1,-1,1]

theorem half_admissible {p : ℕ} [Fact p.Prime] : ¬Witness 3 (halfDigit p) := by
  apply no_witness_of_potential (halfDigit p) curvature3 (by norm_num [curvature3,Fin.sum_univ_succ])
    (fun z => (z.val:ℤ)^2)
  intro a d hd inside
  let y := a+d
  let z := a+2*d
  have ha : a.val<(p+1)/2 := (mem_filter.mp (by simpa using inside 0 : a∈halfDigit p)).2
  have hy : y.val<(p+1)/2 := (mem_filter.mp (by simpa [y] using inside 1 : y∈halfDigit p)).2
  have hz : z.val<(p+1)/2 := (mem_filter.mp (by simpa [z] using inside 2 : z∈halfDigit p)).2
  have eq : ((a.val+z.val:ℕ):ZMod p)=((2*y.val:ℕ):ZMod p) := by
    simp [y,z]; ring
  have e := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at e
  have diff : (a.val:ℤ)≠(y.val:ℤ) := by
    intro h; have same : a=y := ZMod.val_injective p (by exact_mod_cast h)
    exact hd (by dsimp [y] at same; exact add_left_cancel (show a+d=a+0 by simpa using same.symm))
  have e' : (a.val:ℤ)+z.val=2*(y.val:ℤ) := by exact_mod_cast e
  have strict := sq_pos_of_ne_zero (sub_ne_zero.mpr diff)
  change 0<∑ i : Fin 3, curvature3 i*((a+(i.val:ZMod p)*d).val:ℤ)^2
  norm_num [curvature3,Fin.sum_univ_succ]
  simp only [ZMod.cast_eq_val]
  change 0<(a.val:ℤ)^2+(-(2*(y.val:ℤ)^2)+(z.val:ℤ)^2)
  rw [show (z.val:ℤ)=2*y.val-a.val by omega]
  nlinarith only [strict]

/-- The base (p+1)/2 is sharp from both sides for fully permutation-symmetric
three-progression-free subsets of the entire vector space. -/
theorem sharp_symmetric_three {p : ℕ} [Fact p.Prime] (hp : 3≤p) :
    (∀ n, ∃ A : Finset (Fin n → ZMod p), Symmetric A ∧
      (A:Set (Fin n → ZMod p)).IsAPOfLengthFree 3 ∧ ((p+1)/2)^n≤(n+1)^p*A.card) ∧
    ∃ M : ℕ, ∀ n (A : Finset (Fin n → ZMod p)), Symmetric A →
      (A:Set (Fin n → ZMod p)).IsAPOfLengthFree 3 →
        A.card≤(p+1)^((p+1)/2)*((p+1)/2)^n*(n+1)^(M*p) := by
  refine ⟨?_,symmetric_three_upper hp⟩
  intro n; simpa [half_card] using symmetric_lower (by decide : 2≤3) (halfDigit p) half_admissible n

end LTS142.DigitCeiling
