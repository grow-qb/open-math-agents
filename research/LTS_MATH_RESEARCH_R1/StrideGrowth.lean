import ScaleFacts
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Erdos142Window

theorem stride_dvd_of_all {D a : ℕ} (h : ∀ d, 1≤d → d≤D → d∣a) : stride D ∣ a := by
  induction D with
  | zero => exact one_dvd _
  | succ n ih =>
    exact Nat.lcm_dvd (ih fun d h₁ h₂ => h d h₁ (by omega)) (h _ (by omega) le_rfl)

/-- Each d ≥ 2 factors into a prime ≤ D and a cofactor ≤ D/2. -/
theorem stride_dvd_primorial_half (D : ℕ) : stride D ∣ primorial D * stride (D/2) := by
  apply stride_dvd_of_all
  intro d h₁ h₂
  by_cases he : d=1
  · simp [he]
  obtain ⟨q,hq,k,hk⟩ := Nat.exists_prime_and_dvd he
  have hkpos : 0<k := by
    by_contra! hh
    have : k=0 := by omega
    simp_all
  have hqle : q≤D := (Nat.le_of_dvd (by omega : 0<d) ⟨k,hk⟩).trans h₂
  have hk₂ := Nat.mul_le_mul_right k hq.two_le
  have hkle : k≤D/2 := by omega
  rw [hk]
  exact Nat.mul_dvd_mul (hq.dvd_primorial_iff.mpr hqle) (dvd_stride hkpos hkle)

theorem stride_le_four_pow_double (D : ℕ) : stride D ≤ 4^(2*D) := by
  induction D using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d=0
    · subst d; decide
    have hh := ih (d/2) (by omega)
    calc
      stride d ≤ primorial d*stride (d/2) :=
        Nat.le_of_dvd (Nat.mul_pos (primorial_pos _) (stride_pos _)) (stride_dvd_primorial_half d)
      _ ≤ 4^d*4^(2*(d/2)) := Nat.mul_le_mul (primorial_le_four_pow d) hh
      _ ≤ 4^(2*d) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem stride_loss_le_pow (D : ℕ) : stride D * D^9 ≤ 2^(13*D) := by
  have hd : D≤2^D := by
    induction D with
    | zero => decide
    | succ n ih =>
      rw [pow_succ]
      have hpos : 0<(2:ℕ)^n := by positivity
      omega
  calc
    _ ≤ 4^(2*D)*(2^D)^9 := Nat.mul_le_mul (stride_le_four_pow_double _) (Nat.pow_le_pow_left hd _)
    _ = 2^(13*D) := by
      rw [show (4:ℕ)=2^2 by decide, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1; omega

end Erdos142Window
