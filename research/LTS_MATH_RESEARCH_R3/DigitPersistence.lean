import LocalStencils

namespace LTS142.DigitCeiling
open Finset

/-- Every profile with sufficiently many copies of all these symbols is forced. -/
def Persistent {p : ℕ} [NeZero p] (k : ℕ) (D : Finset (ZMod p)) : Prop :=
  ∃ M : ℕ, ∀ (n : ℕ) (T : ZMod p → ℕ), (∀ z∈D, M≤T z) → (∑ z, T z)=n →
    ¬(typeSet (n:=n) T).IsAPOfLengthFree k

theorem persistent_of_array {p k : ℕ} [Fact p.Prime] {C : Type*} [Fintype C]
    (hk : 2≤k) (hkp : k≤p) (D : Finset (ZMod p)) (a d : C → ZMod p)
    (nz : ∃ c, d c≠0) (base : ZMod p → ℕ)
    (counts : ∀ (i : Fin k) z, tally (fun c => a c+(i.val:ZMod p)*d c) z=base z)
    (inside : ∀ c, a c∈D) : Persistent k D := by
  classical
  let i : Fin k := ⟨0,by omega⟩
  have tall (z : ZMod p) : tally a z=base z := by simpa [i] using counts i z
  have total : (∑ z, base z)=Fintype.card C := by simp_rw [←tall]; exact tally_total a
  refine ⟨Fintype.card C,?_⟩
  intro n T hT size
  apply orbit_padding hk hkp a d nz base T counts _ size
  intro z; by_cases h : z∈D
  · exact (single_le_sum (s:=univ) (f:=base) (fun t _ => Nat.zero_le _) (mem_univ z)).trans (total.le.trans (hT z h))
  · have never (c : C) : a c≠z := by rintro rfl; exact h (inside c)
    simp [←tall,tally,never]

theorem persistent_three {p : ℕ} [Fact p.Prime] (hp : 3≤p) (S : Finset (ZMod p))
    (room : 2*Sᶜ.card+1<p) : Persistent 3 S := by
  classical
  have hS : S.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty.mp h] at room; simp [ZMod.card] at room; omega
  let step (x : ↑S) := (dirs3 S room x.val).choose
  have ok (x : ↑S) := (dirs3 S room x.val).choose_spec
  let l (x : ↑S) : ↑S := ⟨offset x.val (step x) (-1),(ok x).2 0⟩
  let r (x : ↑S) : ↑S := ⟨offset x.val (step x) 1,(ok x).2 1⟩
  obtain ⟨n,a,d,B,nz,counts,rows⟩ := stencil_table S hS step (fun x => (ok x).1) l r
    start3 sign3 (fun i : Fin 3 => decide (i.val≠1)) (fun f x => 2*f x.val)
    (by intro f x i; simpa [l,r,ite_not] using three_stencil x.val (step x) f i)
    0 rfl (by decide)
  apply persistent_of_array (by decide : 2≤3) hp S a d nz B counts
  intro c; obtain ⟨x,hx⟩ := rows c
  have eq := hx (0:Fin 3)
  simp only [Fin.val_zero,Nat.cast_zero,zero_mul,add_zero] at eq
  rw [eq]; exact (ok x).2 c.2

theorem persistent_four {p : ℕ} [Fact p.Prime] (hp : 4≤p) (S : Finset (ZMod p))
    (room : 4*Sᶜ.card+1<p) : Persistent 4 S := by
  classical
  have hS : S.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty.mp h] at room; simp [ZMod.card] at room; omega
  let step (x : ↑S) := (dirs4 (by omega) S room x.val).choose
  have ok (x : ↑S) := (dirs4 (by omega) S room x.val).choose_spec
  let l (x : ↑S) : ↑S := ⟨offset x.val (step x) (-2),(ok x).2 0⟩
  let r (x : ↑S) : ↑S := ⟨offset x.val (step x) 2,(ok x).2 3⟩
  obtain ⟨n,a,d,B,nz,counts,rows⟩ := stencil_table S hS step (fun x => (ok x).1) l r
    start4 sign4 (fun i : Fin 4 => decide (i.val=0 ∨ i.val=3))
    (fun f x => f (offset x.val (step x) (-1))+f (offset x.val (step x) 1)+2*f x.val)
    (by intro f x i; simpa [l,r] using four_stencil x.val (step x) f i)
    0 rfl (by decide)
  apply persistent_of_array (by decide : 2≤4) hp S a d nz B counts
  intro c; obtain ⟨x,hx⟩ := rows c
  have eq := hx (0:Fin 4)
  simp only [Fin.val_zero,Nat.cast_zero,Int.cast_zero,zero_mul,add_zero] at eq
  rw [eq]
  have allj (b : Fin 4) : offset x.val (step x) (start4 b)∈S := by
    fin_cases b
    · exact (ok x).2 0
    · exact (ok x).2 2
    · exact (ok x).2 1
    · exact (ok x).2 3
  exact allj c.2

end LTS142.DigitCeiling
