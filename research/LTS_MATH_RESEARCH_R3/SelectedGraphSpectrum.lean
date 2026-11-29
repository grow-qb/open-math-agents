import DerivativeCorrelation
namespace LTS142.FrequencyGraph
open Finset Erdos142Fourier
variable {p : ℕ} [NeZero p] (χ : Character p)

theorem slice_mass (f : ZMod p → ℝ) (bounded : ∀ x, |f x|≤1) (t : ZMod p) :
    (∑ z, ‖hat χ (slice f t) z‖^2)≤1 := by
  have sq (x : ZMod p) : ‖slice f t x‖^2≤1 := by
    have le := mul_le_mul (bounded x) (bounded (x+t)) (abs_nonneg _) (by norm_num)
    have norm : ‖slice f t x‖≤1 := by simpa [slice,Complex.norm_real,Real.norm_eq_abs,abs_mul] using le
    simpa using pow_le_pow_left₀ (norm_nonneg _) norm 2
  have all:=sum_le_sum (s:=univ) (fun x _ => sq x)
  rw [parseval χ] at all; simp [ZMod.card] at all
  have pp : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  apply le_of_mul_le_mul_left (a:=(p:ℝ)) _ pp; simpa using all

theorem selected_mass (f : ZMod p → ℝ) (bounded : ∀ x, |f x|≤1) (ξ : ZMod p → ZMod p) :
    ∃ sel : ZMod p → ZMod p, (∑ h, ‖raw χ f h (ξ h)‖^2)≤(p:ℝ)*∑ t, ‖graphSum χ ξ t (sel t)‖ := by
  classical
  have peak (t : ZMod p) := univ.exists_max_image (fun z => ‖graphSum χ ξ t z‖) univ_nonempty
  let sel := fun t => (peak t).choose
  have cap (t z : ZMod p) : ‖graphSum χ ξ t z‖≤‖graphSum χ ξ t (sel t)‖ :=
    (peak t).choose_spec.2 z (mem_univ _)
  let b := fun t z => ‖hat χ (slice f t) z‖^2
  have row (t : ZMod p) : ‖∑ z, ((b t z:ℝ):ℂ)*graphSum χ ξ t z‖≤‖graphSum χ ξ t (sel t)‖ := by
    have small (z : ZMod p) : ‖((b t z:ℝ):ℂ)*graphSum χ ξ t z‖≤b t z*‖graphSum χ ξ t (sel t)‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (cap t z) (sq_nonneg _)
    have r := (norm_sum_le _ _).trans (sum_le_sum (s:=univ) (fun z _ => small z))
    rw [←sum_mul] at r
    exact r.trans ((mul_le_mul_of_nonneg_right (slice_mass χ f bounded t) (norm_nonneg _)).trans_eq (one_mul _))
  have inner := (norm_sum_le _ _).trans (sum_le_sum (s:=univ) (fun t _ => row t))
  have eq := congrArg norm (spectrum_identity χ f ξ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)),norm_mul,Complex.norm_natCast] at eq
  exact ⟨sel,eq.le.trans (mul_le_mul_of_nonneg_left inner (Nat.cast_nonneg _))⟩
end LTS142.FrequencyGraph
