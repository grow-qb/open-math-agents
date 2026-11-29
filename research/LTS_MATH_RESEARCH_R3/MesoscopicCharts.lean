import MajorArcComparison
namespace LTS142.Charts
open Finset LTS142.Gap LTS142.ScaleLoss Erdos142Fourier
variable {q : ℕ} [NeZero q]

theorem weak_of_budget {k b M P : ℕ} (hk : 2≤k) (hp : 0<P) (size : 0<b*q*M)
    {A : Finset ℕ} (sub : A⊆Icc 1 (b*q*M)) (free : (A:Set ℕ).IsAPOfLengthFree k)
    (budget : (P:ℝ)*(((b*q*extrem k M:ℕ):ℝ)-A.card)≤A.card) : weakArcs (q:=q) b M P A := by
  intro v r small
  have pone : (1:ℝ)≤P := by exact_mod_cast hp
  have mult := mul_le_mul_of_nonneg_right pone (show 0≤|r| *((q*M:ℕ):ℝ) by positivity)
  have sml : |r| *(q*M:ℕ)≤1 := by nlinarith only [mult,small]
  have le := mul_le_mul_of_nonneg_left (balanced_major_arc hk size sub free (standardCharacter q) v r sml)
    (Nat.cast_nonneg (α:=ℝ) P)
  have freq := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) A.card)
  nlinarith only [le,budget,freq]

theorem relative_deficit {k j h P Q : ℕ} (hk : 2≤k) (hp : 0<P) (hq : 0<Q) (fit : Q≤2^h) (large : 2^h≤2*Q)
    (reg : loss k (j+h)-loss k j≤1/(4*(P:ℝ))) :
    (P:ℝ)*(((Q*extrem k (2^j):ℕ):ℝ)-extrem k (Q*2^j))≤extrem k (Q*2^j) := by
  let R := extrem k (2^j)
  let T := extrem k (2^(j+h))
  let a := extrem k (Q*2^j)
  have rpos := extrem_pos hk j
  have c0 : 0<(2:ℝ)^h*R := by dsimp [R]; positivity
  have pp : 0<4*(P:ℝ) := by positivity
  have frac := (logarithmic_deficit (j:=j) (h:=h) hk).trans reg
  change 1-(T:ℝ)/((2:ℝ)^h*R)≤1/(4*(P:ℝ)) at frac
  field_simp [c0.ne',pp.ne', show (R:ℝ)≠0 from rpos.ne'] at frac
  have cleared := (div_le_iff₀ (show (0:ℝ)<R from rpos)).mp frac
  have full : 4*(P:ℝ)*((2:ℝ)^h*R-T)≤(2:ℝ)^h*R := by nlinarith only [cleared]
  have fill := fill_remaining hk hq (M:=2^j) (by positivity) (2^h-Q)
  rw [Nat.add_sub_of_le fit,←pow_add,Nat.add_comm h j] at fill
  have fillR : (T:ℝ)≤a+(((2^h-Q:ℕ):ℝ)*R) := by exact_mod_cast fill
  rw [Nat.cast_sub fit,Nat.cast_pow,Nat.cast_ofNat] at fillR
  have pfill := mul_le_mul_of_nonneg_left fillR (show 0≤4*(P:ℝ) by positivity)
  have size : (2:ℝ)^h*R≤2*Q*R := by exact_mod_cast Nat.mul_le_mul_right R large
  have d : (2:ℝ)*P*((Q:ℝ)*R-a)≤(Q:ℝ)*R := by nlinarith only [pfill,full,size]
  by_cases le : (Q:ℝ)*R≤a
  · have neg := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) P) (sub_nonpos.mpr le)
    change (P:ℝ)*(((Q*R:ℕ):ℝ)-a)≤a; rw [Nat.cast_mul]; exact neg.trans (Nat.cast_nonneg _)
  have one : (1:ℝ)≤P := by exact_mod_cast hp
  have low := mul_le_mul_of_nonneg_right one (sub_nonneg.mpr (le_of_not_ge le))
  change (P:ℝ)*(((Q*R:ℕ):ℝ)-a)≤a; rw [Nat.cast_mul]; nlinarith only [d,low]

theorem mesoscopic_weak {k j h P b : ℕ} (hk : 2≤k) (hp : 0<P) (hb : 0<b)
    (fit : b*q≤2^h) (large : 2^h≤2*(b*q)) (reg : loss k (j+h)-loss k j≤1/(4*(P:ℝ)))
    {A : Finset ℕ} (sub : A⊆Icc 1 (b*q*2^j)) (free : (A:Set ℕ).IsAPOfLengthFree k) (top : A.card=extrem k (b*q*2^j)) :
    weakArcs (q:=q) b (2^j) P A := by
  have hq := NeZero.pos q
  apply weak_of_budget hk hp (by positivity) sub free
  rw [top]; exact relative_deficit hk hp (by positivity) fit large reg
end LTS142.Charts
