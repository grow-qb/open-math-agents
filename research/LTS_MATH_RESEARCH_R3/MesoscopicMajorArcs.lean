import MesoscopicCharts
import GrowingChartWindows
import RationalArcTests
import Mathlib.Data.Nat.Factorial.Basic
namespace LTS142.Charts
open Finset LTS142.Gap

def blocks (H : ℕ) := 2^(2*H^2)/H.factorial
def testLength (H j : ℕ) := blocks H*H.factorial*2^j

theorem block_dimensions (H : ℕ) : 0<blocks H ∧ H*H≤blocks H ∧
    blocks H*H.factorial≤2^(2*H^2) ∧ 2^(2*H^2)≤2*(blocks H*H.factorial) := by
  let T := 2^(H^2)
  have hp := H.factorial_pos
  have small : H.factorial≤T := by
    apply H.factorial_le_pow.trans
    have step := Nat.pow_le_pow_left (show H≤2^H from Nat.lt_two_pow_self.le) H
    simpa [T,←pow_mul,pow_two] using step
  have iden : 2^(2*H^2)=T*T := by dsimp [T]; rw [two_mul,pow_add]
  have cap : T≤blocks H := by
    dsimp [blocks]; rw [iden,Nat.le_div_iff_mul_le hp]; exact Nat.mul_le_mul_left T small
  have tp : 0<T := by dsimp [T]; positivity
  have n := Nat.mod_add_div (2^(2*H^2)) H.factorial
  have rem := Nat.mod_lt (2^(2*H^2)) hp
  have bp := tp.trans_le cap
  have twice : H.factorial≤blocks H*H.factorial := Nat.le_mul_of_pos_left _ bp
  change _%_+H.factorial*(blocks H)=_ at n
  rw [Nat.mul_comm H.factorial] at n
  refine ⟨bp,?_,?_,?_⟩
  · have t : H^2≤T := (show H^2<2^(H^2) from Nat.lt_two_pow_self).le
    simpa [pow_two] using t.trans cap
  · omega
  · omega

/-- Joint angular equidistribution for all exact three- and four-free optimizers on
all but at most 144 H^7 of H^8 scale origins in every translated exponent window. -/
theorem growing_major_arcs {H : ℕ} (hH : 1≤H) (a : ℕ) :
    ∃ E⊆range (H^8), E.card≤144*H^7 ∧ ∀ t∈range (H^8), t∉E →
      ∀ k∈({3,4}:Finset ℕ), ∀ A : Finset ℕ, A⊆Icc 1 (testLength H (a+t)) →
      (A:Set ℕ).IsAPOfLengthFree k → A.card=extrem k (testLength H (a+t)) →
      ∀ d : ℕ, 0<d → d≤H → ∀ (u : ℕ) (r : ℝ), |r| *(testLength H (a+t):ℕ)≤H →
      (H:ℝ)*angularError (2*Real.pi*u/d+r) A (testLength H (a+t))≤6*A.card := by
  haveI : NeZero H.factorial := ⟨Nat.ne_of_gt H.factorial_pos⟩
  obtain ⟨E,sub,card,good⟩:=two_length_exceptions hH (le_refl (2*H^2)) a
  obtain ⟨bp,width,upper,lower⟩:=block_dimensions H
  refine ⟨E,sub,card,?_⟩
  intro t ht out k hk A subA free top d hd dh u r small
  have near := (good t ht out k hk).le
  have kOK : 2≤k := by simp only [mem_insert,mem_singleton] at hk; omega
  have weak := mesoscopic_weak kOK hH bp upper lower near subA free top
  exact width_test bp weak width d u hd (Nat.dvd_factorial hd dh) r small
end LTS142.Charts
