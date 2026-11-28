import ArcCard
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

namespace Erdos142Arcs
open Finset
variable {p : ℕ} [NeZero p]

theorem mem_modes_iff {D m : ℕ} (j : ZMod p) : j ∈ modes D m ↔
    ∃ d : ℕ, 1≤d ∧ d≤D ∧ (d:ZMod p)*j ∈ ball (p/(2*m)) := by
  simp only [modes,mem_biUnion,mem_range,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨d,hd,h⟩
    exact ⟨d+1,by omega,by omega,h⟩
  · rintro ⟨d,hd₁,hd₂,h⟩
    obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
    exact ⟨e,by omega,by simpa only [he,Nat.succ_eq_add_one] using h⟩

/-- The distance in integer numerator units to a nearest multiple of p. -/
theorem rem_distance (a : ℕ) (k : ℤ) :
    (min (a%p) (p-a%p):ℕ) ≤ |(a:ℤ)-(p:ℤ)*k| := by
  have hp : 0<p := NeZero.pos p
  have hr : a%p<p := Nat.mod_lt _ hp
  have he : (a%p:ℕ)+(p:ℤ)*(a/p:ℕ)=(a:ℤ) := by exact_mod_cast Nat.mod_add_div a p
  by_cases h : k≤(a/p:ℕ)
  · have hm := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg p)
    have hl : ((min (a%p) (p-a%p):ℕ):ℤ) ≤ (a%p:ℕ) := by exact_mod_cast min_le_left _ _
    exact hl.trans ((by omega : ((a%p:ℕ):ℤ) ≤ (a:ℤ)-(p:ℤ)*k).trans (le_abs_self _))
  · have hm := mul_le_mul_of_nonneg_left (show ((a/p:ℕ):ℤ)+1≤k by omega) (Int.natCast_nonneg p)
    rw [mul_add,mul_one] at hm
    have hl : ((min (a%p) (p-a%p):ℕ):ℤ) ≤ ((p-a%p:ℕ):ℤ) := by exact_mod_cast min_le_right _ _
    rw [Nat.cast_sub hr.le] at hl
    exact hl.trans ((by omega : (p:ℤ)-(a%p:ℕ) ≤ -((a:ℤ)-(p:ℤ)*k)).trans (neg_le_abs _))

theorem rem_attained (a : ℕ) : ∃ k : ℤ,
    |(a:ℤ)-(p:ℤ)*k| = ((min (a%p) (p-a%p):ℕ):ℤ) := by
  have hr := Nat.mod_lt a (NeZero.pos p)
  have he : (a%p:ℕ)+(p:ℤ)*(a/p:ℕ)=(a:ℤ) := by exact_mod_cast Nat.mod_add_div a p
  by_cases hh : a%p≤p-a%p
  · refine ⟨(a/p:ℕ),?_⟩
    rw [min_eq_left hh,show (a:ℤ)-(p:ℤ)*(a/p:ℕ)=(a%p:ℕ) by omega, abs_of_nonneg (by positivity)]
  · refine ⟨((a/p:ℕ):ℤ)+1,?_⟩
    rw [min_eq_right (by omega),Nat.cast_sub hr.le,mul_add,mul_one,abs_of_nonpos (by omega)]
    omega

theorem outside_iff_distance (D m : ℕ) (hm : 0<m) (j : ZMod p) :
    j ∉ modes D m ↔ ∀ d : ℕ, 1≤d → d≤D → ∀ k : ℤ,
      1/(2*(m:ℝ)) < |(d:ℝ)*j.val/p-k| := by
  have hp : 0<p := NeZero.pos _
  have hpr : 0<(p:ℝ) := by exact_mod_cast hp
  have hmr : 0<(m:ℝ) := by exact_mod_cast hm
  have hdist (a : ℕ) (k : ℤ) :
      (1/(2*(m:ℝ)) < |(a:ℝ)/p-k|) ↔
        (p:ℤ) < 2*(m:ℤ)*|(a:ℤ)-(p:ℤ)*k| := by
    have he : (a:ℝ)/p-k=((a:ℝ)-(p:ℝ)*k)/p := by field_simp
    rw [he,abs_div,abs_of_pos hpr,div_lt_div_iff₀ (by positivity) hpr]
    norm_cast
    simp [mul_comm]
  have hval (d : ℕ) : ((d:ZMod p)*j).val=(d*j.val)%p := by
    rw [ZMod.val_mul,ZMod.val_natCast, Nat.mod_mul_mod]
  simp only [mem_modes_iff,mem_ball_iff m hm,not_exists,not_and,not_le,hval]
  constructor
  · intro h d hd hD k
    rw [← Nat.cast_mul,hdist]
    have hz := rem_distance (p:=p) (d*j.val) k
    have hh : (p:ℤ)<2*(m:ℤ)*((min ((d*j.val)%p) (p-(d*j.val)%p):ℕ):ℤ) := by exact_mod_cast h d hd hD
    exact hh.trans_le (mul_le_mul_of_nonneg_left hz (by positivity))
  · intro h d hd hD
    obtain ⟨k,hk⟩ := rem_attained (p:=p) (d*j.val)
    have hh := h d hd hD k
    rw [← Nat.cast_mul,hdist,hk] at hh
    exact_mod_cast hh

end Erdos142Arcs
