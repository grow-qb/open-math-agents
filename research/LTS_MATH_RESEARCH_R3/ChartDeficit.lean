import FourChartEquivalence
namespace LTS142.Charts
open Finset LTS142.Gap LTS142.ScaleLoss

theorem fill_remaining {k q M : ℕ} (hk : 2≤k) (hq : 0<q) (hm : 0<M) (t : ℕ) :
    extrem k ((q+t)*M)≤extrem k (q*M)+t*extrem k M := by
  induction t with
  | zero => simp
  | succ t ih =>
    have s := subadditive (M:=(q+t)*M) (N:=M) hk (by positivity)
    rw [←Nat.add_assoc,Nat.succ_mul,Nat.succ_mul]; omega

theorem dyadic_deficit {k j h p : ℕ} (hk : 2≤k) (hp : 0<p)
    (reg : loss k (j+h)-loss k j<1/((p:ℝ)*2^h)) :
    p*(2^h*extrem k (2^j)-extrem k (2^(j+h)))<extrem k (2^j) := by
  have z := (logarithmic_deficit (j:=j) (h:=h) hk).trans_lt reg
  have b := extrem_pos hk j
  have pp : 0<(p:ℝ) := by exact_mod_cast hp
  have two : 0<(2:ℝ)^h := by positivity
  have high := ratio_height hk (M:=2^j) (by positivity) h
  rw [←pow_add,Nat.add_comm h j] at high
  have raw : (p:ℝ)*((2:ℝ)^h*extrem k (2^j)-(extrem k (2^(j+h)):ℝ))<extrem k (2^j) := by
    field_simp [pp.ne',b.ne',two.ne'] at z; nlinarith only [z]
  have sub : extrem k (2^(j+h))≤2^h*extrem k (2^j) := by simpa [pow_add,Nat.mul_comm] using high
  have goalR : ((p*(2^h*extrem k (2^j)-extrem k (2^(j+h))):ℕ):ℝ)<extrem k (2^j) := by
    push_cast [Nat.cast_sub sub]
    exact raw
  exact_mod_cast goalR

theorem intermediate_deficit {k j h p q : ℕ} (hk : 2≤k) (hp : 0<p) (hq : 0<q) (fit : q≤2^h)
    (reg : loss k (j+h)-loss k j<1/((p:ℝ)*2^h)) :
    p*(q*extrem k (2^j)-extrem k (q*2^j))<extrem k (2^j) := by
  have src := dyadic_deficit hk hp reg
  have fill := fill_remaining hk hq (M:=2^j) (by positivity) (2^h-q)
  rw [Nat.add_sub_of_le fit,←pow_add,Nat.add_comm h j] at fill
  have count := Nat.sub_mul (2^h) q (extrem k (2^j))
  have total := Nat.mul_le_mul_right (extrem k (2^j)) fit
  have rel : q*extrem k (2^j)-extrem k (q*2^j)≤2^h*extrem k (2^j)-extrem k (2^(j+h)) := by omega
  exact (Nat.mul_le_mul_left p rel).trans_lt src
end LTS142.Charts
