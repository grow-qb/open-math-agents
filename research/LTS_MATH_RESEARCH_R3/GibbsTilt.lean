import LeastLifetime
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential

namespace LTS142.Entropy
open Finset Real

variable {V : Type*}
noncomputable def mass (A : Finset V) (g : V → ℝ) := ∑ x∈A, exp (g x)

theorem mass_pos {A : Finset V} (hA : A.Nonempty) (g : V → ℝ) : 0<mass A g :=
  sum_pos (fun _ _ => exp_pos _) hA

theorem upper_quadratic {u : ℝ} (hu : |u|≤1) : exp u≤1+u+u^2 := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound hu (show 0<2 by decide))).1
  norm_num [sum_range_succ,abs_sq] at h
  nlinarith only [h,sq_nonneg u]

/-- Center a bounded observable at its Gibbs mean. Both signs may be
used for the tilt, without a first-order change in the log partition. -/
theorem two_tilts {A : Finset V} (hA : A.Nonempty) (g f : V → ℝ) {Q t : ℝ}
    (ht : 0≤t) (hsmall : t*Q≤1) (hf : ∀ x∈A, 0≤f x ∧ f x≤Q) :
    ∃ μ : ℝ, Real.log (mass A (fun x => g x+t*(f x-μ)))≤Real.log (mass A g)+t^2*Q^2 ∧
      Real.log (mass A (fun x => g x-t*(f x-μ)))≤Real.log (mass A g)+t^2*Q^2 := by
  classical
  let Z := mass A g
  have hZ : 0<Z := mass_pos hA _
  let μ := (∑ x∈A, exp (g x)*f x)/Z
  have eq : μ*Z=∑ x∈A, exp (g x)*f x := div_mul_cancel₀ _ hZ.ne'
  have hm : 0≤μ := div_nonneg (sum_nonneg (fun x hx => mul_nonneg (exp_pos _).le (hf x hx).1)) hZ.le
  have hμ : μ≤Q := by
    apply (div_le_iff₀ hZ).mpr
    calc
      _ ≤ ∑ x∈A, exp (g x)*Q := sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hf x hx).2 (exp_pos _).le
      _ = Q*Z := by simp [Z,mass,sum_mul,mul_comm Q]
  have centered : ∑ x∈A, exp (g x)*(f x-μ)=0 := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul]
    change _-Z*μ=0; linarith
  have bound (r : ℝ) (hr : |r|=t) :
      Real.log (mass A (fun x => g x+r*(f x-μ)))≤Real.log Z+t^2*Q^2 := by
    have point (x : V) (hx : x∈A) : exp (r*(f x-μ))≤1+r*(f x-μ)+t^2*Q^2 := by
      have hfx := hf x hx
      have hab : |f x-μ|≤Q := abs_le.mpr ⟨by linarith,by linarith⟩
      have huv : |r*(f x-μ)|≤t*Q := by rw [abs_mul,hr]; exact mul_le_mul_of_nonneg_left hab ht
      have sq := pow_le_pow_left₀ (abs_nonneg _) huv 2
      rw [sq_abs,mul_pow t] at sq
      linarith only [upper_quadratic (huv.trans hsmall),sq]
    have hmass : mass A (fun x => g x+r*(f x-μ))≤Z*(1+t^2*Q^2) := by
      calc
        _ = ∑ x∈A, exp (g x)*exp (r*(f x-μ)) := by simp [mass,exp_add]
        _ ≤ ∑ x∈A, exp (g x)*(1+r*(f x-μ)+t^2*Q^2) :=
          sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (point x hx) (exp_pos _).le
        _ = (∑ x∈A, exp (g x))+r*(∑ x∈A, exp (g x)*(f x-μ))+(∑ x∈A, exp (g x))*(t^2*Q^2) := by
          rw [mul_sum,sum_mul,←sum_add_distrib,←sum_add_distrib]; apply sum_congr rfl; intro x _; ring
        _ = _ := by rw [centered]; dsimp [Z,mass]; ring
    have upper := hmass.trans (mul_le_mul_of_nonneg_left (show 1+t^2*Q^2≤exp (t^2*Q^2) by
      linarith only [Real.add_one_le_exp (t^2*Q^2)]) hZ.le)
    have out := Real.log_le_log (mass_pos hA _) upper
    rwa [Real.log_mul hZ.ne' (exp_pos _).ne',Real.log_exp] at out
  refine ⟨μ,bound t (abs_of_nonneg ht),?_⟩
  simpa only [neg_mul,sub_eq_add_neg] using bound (-t) (by rw [abs_neg,abs_of_nonneg ht])

end LTS142.Entropy
