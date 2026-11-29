import RationalArcTests
namespace LTS142.Charts
open Finset LTS142.Gap

def uniformLength (H W P X : ℕ) : Prop :=
  ∀ k∈({3,4}:Finset ℕ), ∀ A : Finset ℕ, A⊆Icc 1 X → (A:Set ℕ).IsAPOfLengthFree k → A.card=extrem k X →
    ∀ d : ℕ, 0<d → d≤H → ∀ (u : ℕ) (r : ℝ), |r| *(X:ℝ)≤W →
    (P:ℝ)*angularError (2*Real.pi*u/d+r) A X≤6*A.card

theorem uniform_of_regular {H W P X : ℕ} (hp : 0<P) (hw : 0<W)
    (good : @regularExtrema H.factorial ⟨Nat.factorial_ne_zero _⟩ (P*W) P X) :
    uniformLength H W P X := by
  haveI : NeZero H.factorial := ⟨Nat.factorial_ne_zero _⟩
  obtain ⟨M,hm,rfl,all⟩:=good
  intro k hk A sub free top d hd dh u r small
  exact width_test (Nat.mul_pos hp hw) (all k hk A sub free top) (le_refl _) d u hd (Nat.dvd_factorial hd dh) r small

theorem cubic_uniform_iff {H W P : ℕ} (hp : 0<P) (hw : 0<W) :
    GlobalComparison ↔ ∃ C : ℕ, ∀ X : ℕ, 0<X → uniformLength H W P X → (extrem 4 X)^3≤C*X*(extrem 3 X)^2 := by
  haveI : NeZero H.factorial := ⟨Nat.factorial_ne_zero _⟩
  constructor
  · rintro ⟨C,h⟩; exact ⟨C,fun X hx _ => h X hx⟩
  rintro ⟨C,h⟩
  exact (comparison_on_arcs (q:=H.factorial) (Nat.mul_pos hp hw) hp).mpr
    ⟨C,fun X hx g => h X hx (uniform_of_regular hp hw g)⟩

theorem historical_uniform_iff {H W P : ℕ} (hp : 0<P) (hw : 0<W) :
    ratioDiverges (fun _ => True) ↔ ratioDiverges (uniformLength H W P) := by
  haveI : NeZero H.factorial := ⟨Nat.factorial_ne_zero _⟩
  constructor
  · intro all T; obtain ⟨L,hL⟩:=all T; exact ⟨L,fun N ge hn _ => hL N ge hn trivial⟩
  intro part; apply (historical_on_arcs (q:=H.factorial) (Nat.mul_pos hp hw) hp).mpr
  intro T; obtain ⟨L,all⟩:=part T
  exact ⟨L,fun N hn hpN g => all N hn hpN (uniform_of_regular hp hw g)⟩
end LTS142.Charts
