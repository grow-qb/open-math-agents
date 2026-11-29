import DigitBox
import SlowModes

namespace LTS142.DigitBox
open Finset Erdos142Fourier
variable {p : ℕ} [NeZero p]

theorem shift_sum_bound (g : ℕ → ℂ) (hg : ∀ i, ‖g i‖≤1) (m r : ℕ) :
    ‖(∑ i∈range m, g (i+r))-∑ i∈range m, g i‖≤2*r := by
  have one := sum_range_add g r m
  have two := sum_range_add g m r
  rw [Nat.add_comm r m] at one
  have eq : (∑ i∈range m, g (i+r))-∑ i∈range m, g i=
      (∑ i∈range r, g (m+i))-∑ i∈range r, g i := by
    simp_rw [Nat.add_comm _ r]; linear_combination one.symm.trans two
  have bd (t : ℕ) : ‖∑ i∈range r, g (t+i)‖≤r := by
    apply (norm_sum_le _ _).trans
    exact (sum_le_sum (fun i _ => hg (t+i))).trans_eq (by simp)
  rw [eq]
  exact (norm_sub_le _ _).trans (by have b:=bd 0; simp only [Nat.zero_add] at b; linarith only [bd m,b])

theorem shift_grid_bound (g : ℕ → ℕ → ℂ) (hg : ∀ i j, ‖g i j‖≤1) (m r s : ℕ) :
    ‖(∑ i∈range m, ∑ j∈range m, g (i+r) (j+s))-∑ i∈range m, ∑ j∈range m, g i j‖≤
      2*m*(r+s:ℝ) := by
  let A := ∑ i∈range m, ∑ j∈range m, g (i+r) (j+s)
  let B := ∑ i∈range m, ∑ j∈range m, g (i+r) j
  let C := ∑ i∈range m, ∑ j∈range m, g i j
  have h1 : ‖A-B‖≤m*(2*s:ℝ) := by
    dsimp only [A,B]; rw [←sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => shift_sum_bound (g (i+r)) (hg _) m s)).trans_eq (by simp))
  have h2 : ‖B-C‖≤m*(2*r:ℝ) := by
    dsimp only [B,C]; rw [sum_comm, sum_comm (s:=range m) (t:=range m) (f:=g),←sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => shift_sum_bound (fun i => g i j) (fun i => hg i j) m r)).trans_eq (by simp))
  change ‖A-C‖≤_
  have z := norm_add_le (A-B) (B-C)
  rw [sub_add_sub_cancel] at z
  linarith only [z,h1,h2]

theorem nat_phase (χ : Character p) (z : ℕ) :
    ‖χ.val (z:ZMod p)-1‖≤z*‖χ.val 1-1‖ := by
  simpa using char_nat_variation χ 1 z

end LTS142.DigitBox
