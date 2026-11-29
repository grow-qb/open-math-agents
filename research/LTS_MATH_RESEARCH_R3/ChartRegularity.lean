import ExtremalScaleLoss
import ResidueCharts
namespace LTS142.Charts
open Finset LTS142.Gap LTS142.ScaleLoss

theorem logarithmic_deficit {k j h : ℕ} (hk : 2≤k) :
    1-(extrem k (2^(j+h)):ℝ)/((2:ℝ)^h*extrem k (2^j))≤loss k (j+h)-loss k j := by
  have b := extrem_pos hk j
  have a := extrem_pos hk (j+h)
  have p : 0<(2:ℝ)^h := by positivity
  have tan := Real.log_le_sub_one_of_pos (div_pos a (mul_pos p b))
  rw [Real.log_div a.ne' (mul_pos p b).ne',Real.log_mul p.ne' b.ne',Real.log_pow] at tan
  simp only [loss,Nat.cast_add]; linarith only [tan]

theorem partition_deficit {q b a : ℕ} (f : Fin q → ℕ) (each : ∀ j, f j≤b) (sum : ∑ j, f j=a) (i : Fin q) :
    a+b≤q*b+f i := by
  have row (j : Fin q) : f j+(b-f j)=b := Nat.add_sub_of_le (each j)
  have total : a+(∑ j, (b-f j))=q*b := by
    rw [←sum,←sum_add_distrib]; simp_rw [row]; simp
  have hit := single_le_sum (f:=fun j => b-f j) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hi := each i
  omega

theorem regular_fibres {k j h p : ℕ} (hk : 2≤k) (hp : 1≤p)
    (f : Fin (2^h) → ℕ) (each : ∀ i, f i≤extrem k (2^j)) (sum : ∑ i, f i=extrem k (2^(j+h)))
    (regular : loss k (j+h)-loss k j<1/((p:ℝ)*2^h)) :
    ∀ i, (p-1)*extrem k (2^j)≤p*f i := by
  intro i
  have b := extrem_pos hk j
  have pp : 0<(p:ℝ) := by exact_mod_cast hp
  have pos : 0<(2:ℝ)^h := by positivity
  have gap := (logarithmic_deficit (j:=j) (h:=h) hk).trans_lt regular
  have low : (2:ℝ)^h*extrem k (2^j)-(extrem k (2^(j+h)):ℝ)<extrem k (2^j)/(p:ℝ) := by
    field_simp [pp.ne',pos.ne',b.ne'] at gap ⊢
    nlinarith only [gap]
  have cap := partition_deficit f each sum i
  have realcap : (extrem k (2^(j+h)):ℝ)+extrem k (2^j)≤(2:ℝ)^h*extrem k (2^j)+f i := by exact_mod_cast cap
  have bd : (extrem k (2^j):ℝ)-(f i:ℝ)<(extrem k (2^j):ℝ)/(p:ℝ) := by linarith only [realcap,low]
  rw [lt_div_iff₀ pp] at bd
  have conclude : ((p:ℝ)-1)*extrem k (2^j)≤(p:ℝ)*f i := by linarith only [show ((p:ℝ)-1)*extrem k (2^j)<(p:ℝ)*f i by nlinarith only [bd]]
  rw [←Nat.cast_one,←Nat.cast_sub hp] at conclude
  exact_mod_cast conclude

theorem all_residues {k j h p : ℕ} (hk : 2≤k) (hp : 1≤p)
    {A : Finset ℕ} (sub : A⊆Icc 1 (2^(j+h))) (free : (A:Set ℕ).IsAPOfLengthFree k)
    (top : A.card=extrem k (2^(j+h))) (regular : loss k (j+h)-loss k j<1/((p:ℝ)*2^h)) :
    ∀ i : Fin (2^h), (p-1)*extrem k (2^j)≤p*(band A (2^h) (2^j) i).card := by
  have factor : (2:ℕ)^h*2^j=2^(j+h) := by rw [←pow_add,Nat.add_comm]
  apply regular_fibres hk hp (fun i => (band A (2^h) (2^j) i).card)
    (fun i => band_cap hk (by positivity) free i) _ regular
  exact (band_total A (factor.symm ▸ sub)).trans top

theorem exceptional_count {k : ℕ} (hk : 3≤k) (m h p : ℕ) (hp : 0<p) :
    ((exceptional k m h (1/((p:ℝ)*2^h))).card:ℝ)≤4*h*p*2^h*Real.sqrt (((m+h:ℕ):ℝ)*Real.log 2) := by
  have pp : 0<(p:ℝ)*2^h := by positivity
  have H := exceptional_bound hk m h (1/((p:ℝ)*2^h))
  field_simp [pp.ne'] at H
  nlinarith only [H]
end LTS142.Charts
