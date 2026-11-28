import TwoArcDigit
import Mathlib.Data.ZMod.Basic

namespace LTS142.TwoArc

def tag (m : ℕ) (s : Fin (5*m)) : ℤ := if s.val<3*m then 0 else 1

def symbol (m : ℕ) (s : Fin (5*m)) : ℤ :=
  if s.val<3*m then 2*(s.val:ℤ)+1-3*m else 2*(s.val:ℤ)+1-8*m

theorem symbol_digit {m : ℕ} (hm : Odd m) (s : Fin (5*m)) :
    Digit (9*(m:ℤ)) (symbol m s) (tag m s) := by
  obtain ⟨j,hj⟩ := hm
  have hs := s.isLt
  by_cases h : s.val<3*m
  · simp only [symbol,tag,if_pos h]
    left
    exact ⟨rfl,⟨(s.val:ℤ)-3*j-1,by omega⟩,by omega,by omega⟩
  · simp only [symbol,tag,if_neg h]
    right
    exact ⟨rfl,⟨(s.val:ℤ)-4*m,by omega⟩,by omega,by omega⟩

def code (m : ℕ) (s : Fin (5*m)) : ZMod (9*m) := (symbol m s:ℤ)

theorem symbol_injective {m : ℕ} (hm : Odd m) : Function.Injective (symbol m) := by
  intro s t he
  obtain ⟨j,hj⟩ := hm
  apply Fin.ext
  unfold symbol at he
  split at he <;> split at he <;> omega

theorem code_injective {m : ℕ} (hm : Odd m) : Function.Injective (code m) := by
  intro s t h
  have hs := digit_bounds (symbol_digit hm s)
  have ht := digit_bounds (symbol_digit hm t)
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (9*m)).mp h
  push_cast at hd
  have hlt : |symbol m t - symbol m s| < 9*(m:ℤ) := by rw [abs_lt]; constructor <;> omega
  apply symbol_injective hm
  by_contra hne
  have hpos : 0 < |symbol m t-symbol m s| := abs_pos.mpr (by omega)
  have hh := Int.le_of_dvd hpos ((dvd_abs _ _).mpr hd)
  omega

theorem weight_bounds {m : ℕ} (hm : Odd m) (s : Fin (5*m)) :
    0≤weight (9*(m:ℤ)) (symbol m s) (tag m s) ∧
      weight (9*(m:ℤ)) (symbol m s) (tag m s) ≤ 2*(9*(m:ℤ))^2 := by
  obtain ⟨ha,hb,hl,hu,_,_⟩ := digit_bounds (symbol_digit hm s)
  have hz : (symbol m s)^2≤(9*(m:ℤ))^2 := by
    nlinarith only [mul_nonneg (show 0≤9*(m:ℤ)-symbol m s by omega)
      (show 0≤9*(m:ℤ)+symbol m s by omega)]
  unfold weight
  constructor
  · positivity
  · have hh := mul_le_mul_of_nonneg_left hb (sq_nonneg (9*(m:ℤ)))
    nlinarith only [hh,hz]

theorem score_modular {m : ℕ} (hm : Odd m) (s t u v : Fin (5*m))
    (ha : code m s+code m u=2*code m t) (hb : code m t+code m v=2*code m u) :
    (symbol m t-symbol m s)^2 ≤ weight (9*(m:ℤ)) (symbol m s) (tag m s) +
      weight (9*(m:ℤ)) (symbol m v) (tag m v) - weight (9*(m:ℤ)) (symbol m t) (tag m t) -
      weight (9*(m:ℤ)) (symbol m u) (tag m u) := by
  have hp : Odd (9*(m:ℤ)) := (show Odd (9:ℤ) by decide).mul (by exact_mod_cast hm)
  apply digit_curvature hp (symbol_digit hm s) (symbol_digit hm t) (symbol_digit hm u) (symbol_digit hm v)
  · have he : ((symbol m s-2*symbol m t+symbol m u:ℤ):ZMod (9*m))=0 := by
      push_cast; change code m s-2*code m t+code m u=0; rw [← ha]; ring
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp he
  · have he : ((symbol m t-2*symbol m u+symbol m v:ℤ):ZMod (9*m))=0 := by
      push_cast; change code m t-2*code m u+code m v=0; rw [← hb]; ring
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp he

end LTS142.TwoArc
