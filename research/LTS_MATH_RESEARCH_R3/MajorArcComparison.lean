import BalancedMajorArcs
namespace LTS142.Charts
open Finset LTS142.Gap
variable {q : ℕ} [NeZero q]

def regularExtrema (b P X : ℕ) : Prop :=
  ∃ M : ℕ, 0<M ∧ X=b*q*M ∧ ∀ k∈({3,4}:Finset ℕ), ∀ A : Finset ℕ,
    A⊆Icc 1 X → (A:Set ℕ).IsAPOfLengthFree k → A.card=extrem k X → weakArcs (q:=q) b M P A

theorem cofinal_regular {b P : ℕ} (hb : 0<b) (hp : 0<P) :
    ∃ B : ℕ, ∀ N : ℕ, 0<N → ∃ X : ℕ, N≤X ∧ X≤2^B*N ∧ regularExtrema (q:=q) b P X := by
  let h := b*q
  let w := window {3,4} h P
  refine ⟨h+1+w,?_⟩
  intro N hn
  let a := Nat.log 2 N
  obtain ⟨t,ht,hit⟩ := regular_in_every_window {3,4}
    (by intro k hk; simp only [mem_insert,mem_singleton] at hk; omega) h P hp (a+1)
  let j := a+1+t
  let X := b*q*2^j
  have hq := NeZero.pos q
  have hbq : 0<b*q := by positivity
  have fit : b*q≤2^h := (show h<2^h from Nat.lt_two_pow_self).le
  have lower : N≤X := by
    have z := Nat.lt_pow_succ_log_self (by decide : 1<2) N
    exact z.le.trans ((Nat.pow_le_pow_right (by decide : 0<2) (show a+1≤j by dsimp [j]; omega)).trans
      (Nat.le_mul_of_pos_left _ hbq))
  have hi : X≤2^(h+1+w)*N := by
    have lhs := Nat.mul_le_mul_right (2^j) fit
    rw [←pow_add] at lhs
    have ee : h+j≤(h+1+w)+a := by dsimp [j,w]; omega
    have up := Nat.pow_le_pow_right (by decide : 0<2) ee
    rw [pow_add 2 (h+1+w) a] at up
    exact lhs.trans (up.trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne')))
  refine ⟨X,lower,hi,2^j,by positivity,rfl,?_⟩
  intro k hk A sub free top
  exact weak_of_regular (by simp only [mem_insert,mem_singleton] at hk; omega) hp hb fit (hit k hk) sub free top

def restrictedComparison (b P : ℕ) : Prop :=
  ∃ C : ℕ, ∀ X : ℕ, 0<X → regularExtrema (q:=q) b P X → (extrem 4 X)^3≤C*X*(extrem 3 X)^2

theorem comparison_on_arcs {b P : ℕ} (hb : 0<b) (hp : 0<P) :
    GlobalComparison ↔ restrictedComparison (q:=q) b P := by
  constructor
  · rintro ⟨C,all⟩; exact ⟨C,fun X hx _ => all X hx⟩
  rintro ⟨C,all⟩
  obtain ⟨B,near⟩:=cofinal_regular (q:=q) hb hp
  refine ⟨C*(2^B)^3,?_⟩
  intro N hn; obtain ⟨X,lo,hi,good⟩:=near N hn
  have pos := lt_of_lt_of_le hn lo
  have r3 := (scale_mono (by decide : 2≤3) pos hi).trans (ratio_height (by decide) hn B)
  have r4 := scale_mono (by decide : 2≤4) hn lo
  have rhs := Nat.mul_le_mul (Nat.mul_le_mul_left C hi) (Nat.pow_le_pow_left r3 2)
  exact (Nat.pow_le_pow_left r4 3).trans ((all X pos good).trans (rhs.trans_eq (by ring)))

def ratioDiverges (test : ℕ → Prop) : Prop :=
  ∀ T : ℕ, ∃ L : ℕ, ∀ N : ℕ, L≤N → 0<N → test N → T*extrem 3 N≤extrem 4 N

theorem historical_on_arcs {b P : ℕ} (hb : 0<b) (hp : 0<P) :
    ratioDiverges (fun _ => True) ↔ ratioDiverges (regularExtrema (q:=q) b P) := by
  constructor
  · intro all T; obtain ⟨L,hL⟩:=all T; exact ⟨L,fun N ge hn _ => hL N ge hn trivial⟩
  intro part T
  obtain ⟨B,near⟩:=cofinal_regular (q:=q) hb hp
  obtain ⟨L,hL⟩:=part (2^B*T)
  refine ⟨L,?_⟩
  intro N ge hn _; obtain ⟨X,lo,hi,good⟩:=near N hn
  have pos := lt_of_lt_of_le hn lo
  have r3 := scale_mono (by decide : 2≤3) hn lo
  have r4 := (scale_mono (by decide : 2≤4) pos hi).trans (ratio_height (by decide) hn B)
  have le := (Nat.mul_le_mul_left (2^B*T) r3).trans ((hL X (ge.trans lo) pos good).trans r4)
  rw [Nat.mul_assoc] at le
  exact Nat.le_of_mul_le_mul_left le (by positivity)
end LTS142.Charts
