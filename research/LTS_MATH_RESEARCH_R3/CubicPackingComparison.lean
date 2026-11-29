import CrossingCostComparison
namespace LTS142.Crossings
open Finset LTS142.Gap LTS142.Charts LTS142.ScaleLoss

theorem dyadic_cubic_inverse (m C : ℕ) :
    inverseAt 3 m^2≤C*inverseAt 4 m^3 ↔
      (extrem 4 (2^m))^3≤C*2^m*(extrem 3 (2^m))^2 := by
  let n := (2:ℝ)^m
  let a : ℝ := extrem 3 (2^m)
  let b : ℝ := extrem 4 (2^m)
  have ap : 0<a := extrem_pos (by decide : 2≤3) m
  have bp : 0<b := extrem_pos (by decide : 2≤4) m
  have np : 0<n := by dsimp [n]; positivity
  change (n/a)^2≤(C:ℝ)*(n/b)^3 ↔ _
  rw [div_pow,div_pow,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    show (C:ℝ)*n^3*a^2=n^2*((C:ℝ)*n*a^2) by ring,mul_le_mul_iff_right₀ (sq_pos_of_pos np)]
  dsimp [a,b,n]; exact_mod_cast Iff.rfl

theorem dyadic_cubic : GlobalComparison ↔ ∃ C : ℕ, ∀ m : ℕ, inverseAt 3 m^2≤C*inverseAt 4 m^3 := by
  constructor
  · rintro ⟨C,h⟩; exact ⟨C,fun m => (dyadic_cubic_inverse m C).mpr (h _ (by positivity))⟩
  rintro ⟨C,h⟩; refine ⟨8*C,?_⟩
  intro N hn; let m := Nat.log 2 N
  have lo := Nat.pow_log_le_self 2 hn.ne'
  have hi := (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le
  change N≤2^(m+1) at hi; rw [pow_succ'] at hi
  have four := (scale_mono (by decide : 2≤4) hn hi).trans (by simpa using ratio_height (by decide : 2≤4) (M:=2^m) (by positivity) 1 : extrem 4 (2*2^m)≤2*extrem 4 (2^m))
  have three := scale_mono (by decide : 2≤3) (M:=2^m) (by positivity) lo
  have s := ((dyadic_cubic_inverse m C).mp (h m)).trans (Nat.mul_le_mul (Nat.mul_le_mul_left C lo) (Nat.pow_le_pow_left three 2))
  have m8 := Nat.mul_le_mul_left 8 s
  have f3:=Nat.pow_le_pow_left four 3
  nlinarith only [m8,f3]

theorem packing_inverse {k : ℕ} (hk : 2≤k) (m : ℕ) :
    packingSum k m≤2*inverseAt k m ∧ inverseAt k m≤k*packingSum k m :=
  ⟨(packing_sum_bounds hk m).1.trans (cumulative_bounds hk m).2,
   (cumulative_bounds hk m).1.trans (packing_sum_bounds hk m).2⟩

theorem cubic_packing : GlobalComparison ↔ ∃ C : ℕ, ∀ m : ℕ, packingSum 3 m^2≤C*packingSum 4 m^3 := by
  rw [dyadic_cubic]; constructor
  · rintro ⟨C,h⟩; refine ⟨256*C,?_⟩; intro m
    have p3 := packing_inverse (by decide : 2≤3) m
    have p4 := packing_inverse (by decide : 2≤4) m
    have n3 : 0≤packingSum 3 m := by unfold packingSum; apply add_nonneg (by norm_num); apply sum_nonneg; intro i _; dsimp [packingLoss]; positivity
    have n4 : 0≤ inverseAt 4 m := by unfold inverseAt; positivity
    have a := pow_le_pow_left₀ n3 p3.1 2
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n4 p4.2 3) (Nat.cast_nonneg (α:=ℝ) C)
    push_cast at a b ⊢; nlinarith only [a,b,h m]
  rintro ⟨C,h⟩; refine ⟨72*C,?_⟩; intro m
  have p3 := packing_inverse (by decide : 2≤3) m
  have p4 := packing_inverse (by decide : 2≤4) m
  have n3 : 0≤ inverseAt 3 m := by unfold inverseAt; positivity
  have n4 : 0≤packingSum 4 m := by unfold packingSum; apply add_nonneg (by norm_num); apply sum_nonneg; intro i _; dsimp [packingLoss]; positivity
  have a := pow_le_pow_left₀ n3 p3.2 2
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n4 p4.1 3) (Nat.cast_nonneg (α:=ℝ) C)
  push_cast at a b ⊢; nlinarith only [a,b,h m]
end LTS142.Crossings
