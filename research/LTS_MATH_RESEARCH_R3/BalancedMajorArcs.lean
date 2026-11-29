import BalancedQuadrature
import ChartMajorArcs
namespace LTS142.Charts
open Finset Erdos142Fourier LTS142.Gap LTS142.ScaleLoss
variable {q : ℕ} [NeZero q]
noncomputable def arcError (χ : Character q) (v : ZMod q) (angle : ℝ) (A : Finset ℕ) (X : ℕ) : ℝ :=
  ‖(∑ x∈A, mixedPhase χ v angle x)-((A.card:ℂ)/X)*(∑ x∈Icc 1 X, mixedPhase χ v angle x)‖

def weakArcs (b M P : ℕ) (A : Finset ℕ) : Prop :=
  ∀ (v : ZMod q) (r : ℝ), (P:ℝ)*|r| *(q*M:ℕ)≤1 →
    (P:ℝ)*arcError (standardCharacter q) v r A (b*q*M)≤6*A.card

theorem balanced_major_arc {k b M : ℕ} (hk : 2≤k) (size : 0<b*q*M)
    {A : Finset ℕ} (sub : A⊆Icc 1 (b*q*M)) (free : (A:Set ℕ).IsAPOfLengthFree k)
    (χ : Character q) (v : ZMod q) (r : ℝ) (small : |r| *(q*M:ℕ)≤1) :
    arcError χ v r A (b*q*M)≤2*A.card*(2*|r| *(q*M:ℕ))+2*(((b*q*extrem k M:ℕ):ℝ)-A.card) := by
  apply centered_table hk (NeZero.pos q) size sub free _ (fun i j => χ.val (v*((j:ZMod q)+1))*rotation r (i*(q*M)))
  · intro i hi j hj; simp [χ.norm_one,rot_unit]
  · intro i hi j hj u hu; exact cell_phase_difference χ v r small i j u hj hu

theorem weak_of_regular {k j h P b : ℕ} (hk : 2≤k) (hp : 0<P) (hb : 0<b) (fit : b*q≤2^h)
    (reg : loss k (j+h)-loss k j<1/((P:ℝ)*2^h)) {A : Finset ℕ}
    (sub : A⊆Icc 1 (b*q*2^j)) (free : (A:Set ℕ).IsAPOfLengthFree k)
    (top : A.card=extrem k (b*q*2^j)) : weakArcs (q:=q) b (2^j) P A := by
  let M := 2^j
  have hq := NeZero.pos q
  have hbq : 0<b*q := by positivity
  have hM : 0<M := by dsimp [M]; positivity
  have defic := intermediate_deficit hk hp hbq fit reg
  change P*(b*q*extrem k M-extrem k (b*q*M))<extrem k M at defic
  rw [←top] at defic
  have upper : A.card≤b*q*extrem k M := by
    have cap := sum_le_sum (s:=range b) (fun i _ => sum_le_sum (s:=range q) (fun r _ => band_cap (M:=M) hk hq free (i*(q*M)+r)))
    change (∑ i∈range b,∑ r∈range q,(cell A q M i r).card)≤_ at cap
    rw [count_partition sub] at cap; simpa [mul_assoc] using cap
  have rle : extrem k M≤A.card := by rw [top]; exact scale_mono hk hM (Nat.le_mul_of_pos_left _ hbq)
  have dr : (P:ℝ)*(((b*q*extrem k M:ℕ):ℝ)-A.card)≤A.card := by
    have hh : ((P*(b*q*extrem k M-A.card):ℕ):ℝ)≤A.card := by exact_mod_cast defic.le.trans rle
    simpa only [Nat.cast_mul,Nat.cast_sub upper] using hh
  intro v r small
  change (P:ℝ)*|r| *(q*M:ℕ)≤1 at small
  have pone : (1:ℝ)≤P := by exact_mod_cast hp
  have nr : 0≤|r| *((q*M:ℕ):ℝ) := by positivity
  have sml : |r| *(q*M:ℕ)≤1 := by
    have zz := mul_le_mul_of_nonneg_right pone nr
    nlinarith only [zz,small]
  have cap := balanced_major_arc hk (Nat.mul_pos hbq hM) sub free (standardCharacter q) v r sml
  have le := mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℝ) P)
  have freq := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) A.card)
  change (P:ℝ)*arcError _ _ _ _ (b*q*M)≤6*A.card
  nlinarith only [le,dr,freq]
end LTS142.Charts
