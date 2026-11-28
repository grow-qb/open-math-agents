import ThreeLayerGeometry
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace LTS142.ThreeLayer
open Finset

/-- Half the number of transverse mesh cells in one component of a row. -/
def width (i : ℕ) : ℕ :=
  if i<767 then min 1536 (512+2*i)-1
  else if i<768 then 0
  else if i<1152 then min 768 (2560-2*(i+1))-1
  else 2432-2*(i+1)-1

def slots (i : ℕ) : ℕ := (if i<768 then 2 else 4)*width i

def cumulative : ℕ → ℕ
  | 0 => 0
  | n+1 => cumulative n+slots n

theorem cumulative_eq_sum (n : ℕ) : cumulative n=∑ i∈range n, slots i := by
  induction n with
  | zero => simp [cumulative]
  | succ n ih => simp [cumulative,ih,sum_range_succ]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem mesh_count : ∑ i : Fin 1536, slots i.val=2760198 := by
  rw [Fin.sum_univ_eq_sum_range,← cumulative_eq_sum]
  rfl

theorem low_row {i : ℕ} (hi : i<768) (hw : 0<width i) :
    6144*(4*((i:ℤ)+1))≤3070*6144 ∧
    4*(width i:ℤ)<6144 ∧ 3*(4*(width i:ℤ))<6144+6*(4*(i:ℤ)) := by
  unfold width at *
  split <;> split at hw <;> omega

theorem high_row {i : ℕ} (hi : 768≤i) (hw : 0<width i) :
    6144≤2*(4*(i:ℤ)) ∧ 2*(4*(width i:ℤ))<6144 ∧
    3*(4*(width i:ℤ))<5*6144-6*(4*((i:ℤ)+1)) ∧
    (4*(4*((i:ℤ)+1))≤3*6144 ∨ 12*(4*(width i:ℤ))<19*6144-24*(4*((i:ℤ)+1))) := by
  simp only [width,show ¬i<767 by omega,show ¬i<768 by omega,if_false] at *
  split <;> split at hw <;> omega

/-- Geometry of an entire scaled rectangle, uniformly in its integer
scale. The transverse lift is measured at four times the original scale. -/
theorem low_box {R t s i : ℤ} (hR : 0<R) {a : ℤ}
    (h₁ : 6144*(4*(i+1))≤3070*6144)
    (h₂ : 4*a<6144) (h₃ : 3*(4*a)<6144+6*(4*i))
    (ht₀ : 0≤t) (ht₁ : (4*i)*R≤t) (ht₂ : t<(4*(i+1))*R) (hs : |s|≤a*R) :
    Low (6144*R) t (4*s) := by
  unfold Low
  rw [abs_mul,show |(4:ℤ)|=4 by decide]
  have hu := mul_le_mul_of_nonneg_right h₁ hR.le
  have hr := mul_lt_mul_of_pos_right h₂ hR
  have hl := mul_lt_mul_of_pos_right h₃ hR
  exact ⟨ht₀,by linarith only [hu,ht₂],by linarith only [hr,hs],by linarith only [hl,hs,ht₁]⟩

theorem high_box {R t s i a : ℤ} (hR : 0<R)
    (h₁ : 6144≤2*(4*i)) (h₂ : 2*(4*a)<6144)
    (h₃ : 3*(4*a)<5*6144-6*(4*(i+1)))
    (h₄ : 4*(4*(i+1))≤3*6144 ∨ 12*(4*a)<19*6144-24*(4*(i+1)))
    (ht₁ : (4*i)*R≤t) (ht₂ : t<(4*(i+1))*R) (hs : |s|≤a*R) :
    High (6144*R) t (4*s) := by
  unfold High
  rw [abs_mul,show |(4:ℤ)|=4 by decide]
  have hl := mul_le_mul_of_nonneg_right h₁ hR.le
  have hr := mul_lt_mul_of_pos_right h₂ hR
  have hu := mul_lt_mul_of_pos_right h₃ hR
  refine ⟨by linarith only [hl,ht₁],by linarith only [hr,hs],by linarith only [hu,ht₂,hs],?_⟩
  rcases h₄ with h|h
  · exact Or.inl (by linarith only [mul_le_mul_of_nonneg_right h hR.le,ht₂])
  · exact Or.inr (by linarith only [mul_lt_mul_of_pos_right h hR,ht₂,hs])

end LTS142.ThreeLayer
