import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Exact finite counting bounds for the excluded rational arcs. Residues
at both endpoints of the closed arcs are included. -/
namespace Erdos142Arcs
open Finset
variable {p : ℕ} [NeZero p]

def ball (r : ℕ) : Finset (ZMod p) :=
  univ.filter fun x => x.val ≤ r ∨ p-x.val ≤ r

def modes (D m₀ : ℕ) : Finset (ZMod p) :=
  (range D).biUnion fun d => univ.filter fun x : ZMod p =>
    (↑(d+1) : ZMod p)*x ∈ ball (p/(2*m₀))

theorem ball_card (r : ℕ) : (ball (p := p) r).card ≤ 2*r+1 := by
  let target := range (r+1) ∪ Ico (p-r) p
  have h : (ball (p := p) r).card ≤ target.card := by
    apply card_le_card_of_injOn ZMod.val
    · intro x hx
      have ht := ZMod.val_lt x
      have hx' : x.val ≤ r ∨ p-x.val ≤ r := (mem_filter.mp hx).2
      simp only [target, mem_coe, mem_union, mem_range, mem_Ico]
      omega
    · exact (ZMod.val_injective p).injOn
  have ht : target.card ≤ (range (r+1)).card+(Ico (p-r) p).card := card_union_le ..
  simp only [card_range, Nat.card_Ico] at ht
  omega

theorem modes_card (D m₀ : ℕ) (hp : p.Prime) (hD : D < p) :
    (modes (p := p) D m₀).card ≤ D*(2*(p/(2*m₀))+1) := by
  unfold modes
  conv_rhs => rw [← card_range D]
  apply card_biUnion_le_card_mul
  intro d hd
  have hd' := mem_range.mp hd
  let r := p/(2*m₀)
  have hu : IsUnit ((d+1 : ℕ) : ZMod p) := by
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hh := Nat.le_of_dvd (show 0 < d+1 by omega) h
    omega
  refine le_trans (card_le_card_of_injOn (fun x : ZMod p => (↑(d+1) : ZMod p)*x)
    (t := ball r) (fun _ hx => (mem_filter.mp hx).2) ?_) (ball_card r)
  intro a _ b _ hab
  exact hu.mul_right_inj.mp hab

/-- The integer residue test used by modes expresses the closed arc of
half-width 1/(2m) after multiplying the phase by its denominator. -/
theorem mem_ball_iff (m : ℕ) (hm : 0<m) (x : ZMod p) :
    x ∈ ball (p/(2*m)) ↔ 2*m*min x.val (p-x.val) ≤ p := by
  simp only [ball, mem_filter, mem_univ, true_and]
  rw [Nat.mul_comm (2*m), ← Nat.le_div_iff_mul_le (by omega : 0<2*m), min_le_iff]


theorem floor_window {N K : ℕ} (hK : 0 < K) (hN : K ≤ N) :
    0 < N/K ∧ N ≤ 2*K*(N/K) ∧ K*(N/K) ≤ N := by
  have hq := Nat.div_pos hN hK
  have h := Nat.mod_add_div N K
  have hr := Nat.mod_lt N hK
  have hKq : K ≤ K*(N/K) := by
    calc K = K*1 := by simp
         _ ≤ _ := Nat.mul_le_mul_left K hq
  exact ⟨hq, by nlinarith only [h,hr,hKq], by omega⟩

theorem ambient_modes_card (D N : ℕ) (hp : p.Prime) (hD : D < p) (hd : 1≤D)
    (hN : D^4≤N) (hpN : p ≤ 4*N) :
    (modes (p := p) D (N/D^4)).card ≤ 9*D^5 := by
  let m₀ := N/D^4
  have hD4 : 0 < D^4 := by positivity
  have ⟨hm, hf, _⟩ := floor_window hD4 hN
  have h₁ := Nat.div_mul_le_self p (2*m₀)
  have h₂ : (2*(p/(2*m₀))) * m₀ ≤ (8*D^4)*m₀ := by
    change N ≤ 2*D^4*m₀ at hf
    nlinarith only [h₁,hpN,hf]
  have h₃ : 2*(p/(2*m₀)) ≤ 8*D^4 := Nat.le_of_mul_le_mul_right h₂ hm
  calc
    _ ≤ D*(2*(p/(2*m₀))+1) := modes_card D m₀ hp hD
    _ ≤ D*(9*D^4) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

end Erdos142Arcs
