import ExtremalSubadd
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

namespace LTS142.ScaleLoss
open Finset LTS142.Gap LTS142.Rulers
noncomputable def loss (k j : ℕ) := (j:ℝ)*Real.log 2-Real.log (extrem k (2^j))

theorem extrem_pos {k : ℕ} (hk : 2≤k) (j : ℕ) : 0<(extrem k (2^j):ℝ) := by
  exact_mod_cast (extremal_range (show 0<(2:ℕ)^j by positivity) hk).1

theorem loss_nonneg {k : ℕ} (hk : 2≤k) (j : ℕ) : 0≤loss k j := by
  have cap : (extrem k (2^j):ℝ)≤(2:ℝ)^j := by
    exact_mod_cast (extremal_range (show 0<(2:ℕ)^j by positivity) hk).2
  have h := Real.log_le_log (extrem_pos hk j) cap
  rw [Real.log_pow] at h; unfold loss; linarith

theorem loss_mono {k : ℕ} (hk : 2≤k) : Monotone (loss k) := by
  apply monotone_nat_of_le_succ; intro j
  have s := subadditive (k:=k) (M:=2^j) (N:=2^j) hk (by positivity)
  rw [←two_mul,←pow_succ',←two_mul] at s
  have cap : (extrem k (2^(j+1)):ℝ)≤2*(extrem k (2^j):ℝ) := by exact_mod_cast s
  have h := Real.log_le_log (extrem_pos hk (j+1)) cap
  rw [Real.log_mul (by norm_num) (extrem_pos hk _).ne'] at h
  simp only [loss,Nat.cast_add,Nat.cast_one]; linarith

theorem loss_budget {k : ℕ} (hk : 3≤k) (j : ℕ) : loss k j≤4*Real.sqrt ((j:ℝ)*Real.log 2) := by
  let N := (2:ℕ)^j
  have hb := Behrend.roth_lower_bound (N:=N)
  rw [←Erdos142Ambient.official_r3_eq] at hb
  have m := length_monotone (N:=N) (show 0<N by dsimp [N]; positivity) (by decide : 2≤3) hk
  have lower : (N:ℝ)*Real.exp (-4*Real.sqrt (Real.log N))≤extrem k N := hb.trans (by exact_mod_cast m)
  have np : 0<(N:ℝ) := by dsimp [N]; positivity
  have h := Real.log_le_log (mul_pos np (Real.exp_pos _)) lower
  rw [Real.log_mul np.ne' (Real.exp_pos _).ne',Real.log_exp] at h
  have er : Real.log (N:ℝ)=(j:ℝ)*Real.log 2 := by simp [N,Real.log_pow]
  rw [er] at h; unfold loss; dsimp [N] at h; linarith

theorem increments (f : ℕ → ℝ) {m h : ℕ} (mono : Monotone f) (pos : ∀ j, 0≤f j) :
    (∑ j∈range m, (f (j+h)-f j))≤h*f (m+h) := by
  have eq : (∑ j∈range m, f (j+h))+(∑ i∈range h, f i)=
      (∑ j∈range m, f j)+(∑ i∈range h, f (m+i)) := by
    have a := sum_range_add f h m
    have b := sum_range_add f m h
    rw [Nat.add_comm h m] at a
    simpa only [Nat.add_comm _ h,add_comm (∑ i ∈ range h, f i) _] using a.symm.trans b
  have hi := sum_le_sum (s:=range h) (fun i hi => mono (Nat.add_le_add_left (mem_range.mp hi).le m))
  simp only [sum_const,card_range,nsmul_eq_mul] at hi
  rw [sum_sub_distrib]; linarith only [eq,hi,sum_nonneg (s:=range h) (fun i _ => pos i)]

noncomputable def exceptional (k m h : ℕ) (δ : ℝ) : Finset ℕ := by
  classical
  exact (range m).filter (fun j => δ≤loss k (j+h)-loss k j)

theorem exceptional_bound {k : ℕ} (hk : 3≤k) (m h : ℕ) (δ : ℝ) :
    (exceptional k m h δ).card*δ≤4*h*Real.sqrt (((m+h:ℕ):ℝ)*Real.log 2) := by
  have mono := loss_mono (show 2≤k by omega)
  have low := sum_le_sum (s:=exceptional k m h δ) (f:=fun _ => δ)
    (g:=fun j => loss k (j+h)-loss k j) (fun j hj => (mem_filter.mp hj).2)
  have all := sum_le_sum_of_subset_of_nonneg (f:=fun j => loss k (j+h)-loss k j) (show exceptional k m h δ⊆range m from filter_subset _ _)
    (fun j _ _ => sub_nonneg.mpr (mono (Nat.le_add_right j h)))
  have high := increments (loss k) mono (loss_nonneg (show 2≤k by omega)) (m:=m) (h:=h)
  have cap := mul_le_mul_of_nonneg_left (loss_budget hk (m+h)) (Nat.cast_nonneg (α:=ℝ) h)
  simp only [sum_const,nsmul_eq_mul] at low
  exact low.trans (all.trans (high.trans (cap.trans_eq (by ring))))
end LTS142.ScaleLoss
