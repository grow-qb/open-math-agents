import SeparatedDigits
import ChartRegularity
namespace LTS142.Charts
open Finset LTS142.Gap LTS142.ScaleLoss

theorem product_loss {k : ℕ} (hk : 3≤k) (a h : ℕ) :
    loss k (a+h)-loss k a≤Real.log 2+4*Real.sqrt ((h:ℝ)*Real.log 2) := by
  cases h with
  | zero => simp [Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
  | succ h =>
    have raw := product_lower hk (show 0<(2:ℕ)^a by positivity) (show 0<(2:ℕ)^h by positivity)
    have ex : 2*(2:ℕ)^a*2^h=2^(a+(h+1)) := by rw [←pow_succ',←pow_add]; congr 1; omega
    rw [ex,←Erdos142Ambient.official_r3_eq] at raw
    have re : (extrem k (2^a):ℝ)*(extrem 3 (2^h):ℝ)≤extrem k (2^(a+(h+1))) := by exact_mod_cast raw
    have pk := extrem_pos (show 2≤k by omega) a
    have p3 := extrem_pos (by decide : 2≤3) h
    have log := Real.log_le_log (mul_pos pk p3) re
    rw [Real.log_mul pk.ne' p3.ne'] at log
    have lo := loss_budget (by decide : 3≤3) h
    have root := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (show (h:ℝ)≤(h+1:ℕ) by exact_mod_cast Nat.le_succ h)
      (Real.log_nonneg (by norm_num : (1:ℝ)≤2)))
    simp only [loss,Nat.cast_add,Nat.cast_one] at lo ⊢
    push_cast at root
    linarith only [log,lo,root]

noncomputable def localBad (k a m h : ℕ) (δ : ℝ) : Finset ℕ := by
  classical
  exact (range m).filter (fun t => δ≤loss k (a+t+h)-loss k (a+t))

theorem uniform_exceptions {k : ℕ} (hk : 3≤k) (a m h : ℕ) (δ : ℝ) :
    (localBad k a m h δ).card*δ≤h*(Real.log 2+4*Real.sqrt (((m+h:ℕ):ℝ)*Real.log 2)) := by
  let F (t : ℕ) := loss k (a+t)-loss k a
  have mono := loss_mono (show 2≤k by omega)
  have inc := increments F (m:=m) (h:=h) (fun i j hij => sub_le_sub_right (mono (by omega)) _)
    (fun j => sub_nonneg.mpr (mono (Nat.le_add_right a j)))
  have low := sum_le_sum (s:=localBad k a m h δ) (f:=fun _ => δ) (g:=fun t => loss k (a+t+h)-loss k (a+t))
     (fun t ht => (mem_filter.mp ht).2)
  have all := sum_le_sum_of_subset_of_nonneg (f:=fun t => loss k (a+t+h)-loss k (a+t))
    (show localBad k a m h δ⊆range m from filter_subset _ _) (fun t _ _ => sub_nonneg.mpr (mono (by omega)))
  dsimp only [F] at inc; simp only [sub_sub_sub_cancel_right,←Nat.add_assoc] at inc
  simp only [sum_const,nsmul_eq_mul] at low
  exact low.trans (all.trans (inc.trans (mul_le_mul_of_nonneg_left (by simpa only [Nat.add_assoc] using product_loss hk a (m+h)) (Nat.cast_nonneg _))))

theorem some_common_scale (ks : Finset ℕ) (hk : ∀ k∈ks, 3≤k) (a m h : ℕ) {δ : ℝ} (hd : 0<δ)
    (room : ks.card*h*(Real.log 2+4*Real.sqrt (((m+h:ℕ):ℝ)*Real.log 2))<m*δ) :
    ∃ t<m, ∀ k∈ks, loss k (a+t+h)-loss k (a+t)<δ := by
  classical
  let bad := ks.biUnion fun k => localBad k a m h δ
  have le := card_biUnion_le (s:=ks) (t:=fun k => localBad k a m h δ)
  have le' : (bad.card:ℝ)≤∑ k∈ks, ((localBad k a m h δ).card:ℝ) := by exact_mod_cast le
  have cap := sum_le_sum (s:=ks) (fun k hK => uniform_exceptions (hk k hK) a m h δ)
  rw [←sum_mul] at cap
  simp only [sum_const,nsmul_eq_mul] at cap
  have nbad : bad.card<m := by
    by_contra! no; have big : (m:ℝ)≤bad.card := by exact_mod_cast no
    have e := mul_le_mul_of_nonneg_right (big.trans le') hd.le
    nlinarith only [e,cap,room]
  have ns : ¬range m⊆bad := fun sub => (not_le_of_gt nbad) (by simpa using card_le_card sub)
  obtain ⟨t,ht,miss⟩ := not_subset.mp ns
  refine ⟨t,mem_range.mp ht,?_⟩
  intro k kin; by_contra! high
  exact miss (mem_biUnion.mpr ⟨k,kin,mem_filter.mpr ⟨ht,high⟩⟩)
end LTS142.Charts
