import SaturatedPackingCost
import ShortfallCriterion
namespace LTS142.Crossings
open Filter Finset LTS142.Gap LTS142.Charts LTS142.ScaleLoss

noncomputable def packingLoss (k j : ℕ) := (2:ℝ)^j*cheapest k (2^j)/(extrem k (2^j):ℝ)^2
noncomputable def packingSum (k m : ℕ) := 1+∑ j∈range m, packingLoss k j

theorem scaled_cost_bounds {k : ℕ} (hk : 2≤k) (j : ℕ) :
    packingLoss k j≤shortfall k j ∧ shortfall k j≤k*packingLoss k j := by
  let M := 2^j
  have cap := ratio_height hk (M:=M) (by dsimp [M]; positivity) 1
  simp only [pow_one] at cap
  have c:=cheapest_bounds hk (M:=M) (by dsimp [M]; positivity)
  have form : ((blockDeficit k M:ℕ):ℝ)=2*(extrem k M:ℝ)-extrem k (2*M) := by
    simp only [blockDeficit,Nat.cast_sub cap,Nat.cast_mul,Nat.cast_ofNat]
  have lo : (cheapest k M:ℝ)≤(blockDeficit k M:ℕ) := by exact_mod_cast c.1
  have hi : ((blockDeficit k M:ℕ):ℝ)≤(k:ℝ)*cheapest k M := by exact_mod_cast c.2
  let w := (2:ℝ)^j/(extrem k M:ℝ)^2
  have scale : 0≤w := by dsimp [w]; positivity
  have L:=mul_le_mul_of_nonneg_left lo scale
  have U:=mul_le_mul_of_nonneg_left hi scale
  have s : shortfall k j=w*(blockDeficit k M:ℕ) := by rw [form]; unfold shortfall; rw [pow_succ']; dsimp [M,w]; ring
  have v : packingLoss k j=w*cheapest k M := by unfold packingLoss; dsimp [M,w]; ring
  rw [s,v]; exact ⟨L,by nlinarith only [U]⟩

theorem packing_sum_bounds {k : ℕ} (hk : 2≤k) (m : ℕ) :
    packingSum k m≤cumulative k m ∧ cumulative k m≤k*packingSum k m := by
  have lo:=sum_le_sum (s:=range m) (fun j _ => (scaled_cost_bounds hk j).1)
  have hi:=sum_le_sum (s:=range m) (fun j _ => (scaled_cost_bounds hk j).2)
  rw [←mul_sum] at hi; unfold packingSum cumulative
  have kk : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
  constructor <;> linarith only [lo,hi,kk]

theorem historical_packing :
    ((fun N : ℕ => (extrem 3 N:ℝ)) =o[atTop] (fun N : ℕ => (extrem 4 N:ℝ))) ↔
      (packingSum 4)=o[atTop](packingSum 3) := by
  have pos (k m : ℕ) : 0≤packingSum k m := by
    unfold packingSum; apply add_nonneg (by norm_num); exact sum_nonneg (fun j _ => by dsimp [packingLoss]; positivity)
  have cp (k m : ℕ) (hk : 2≤k) := (pos k m).trans (packing_sum_bounds hk m).1
  rw [cumulative_historical,←dominated_iff (fun m => cp 4 m (by decide)) (fun m => cp 3 m (by decide)),
    ←dominated_iff (pos 4) (pos 3)]
  constructor <;> intro h T
  · filter_upwards [h (3*T)] with m g
    have f := mul_le_mul_of_nonneg_left (packing_sum_bounds (by decide : 2≤4) m).1 (Nat.cast_nonneg (α:=ℝ) T)
    have r := (packing_sum_bounds (by decide : 2≤3) m).2
    push_cast at g r; linarith only [f,g,r]
  · filter_upwards [h (4*T)] with m g
    have f := mul_le_mul_of_nonneg_left (packing_sum_bounds (by decide : 2≤4) m).2 (Nat.cast_nonneg (α:=ℝ) T)
    have r := (packing_sum_bounds (by decide : 2≤3) m).1
    push_cast at g f; linarith only [f,g,r]
end LTS142.Crossings
