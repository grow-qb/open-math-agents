import ModulatedCount

/-! The Fejér weight is implemented as a pair of uniform shifts. This gives
the spatial support and its nonnegative frequency weights from the same sum. -/
namespace Erdos142Fourier
open Finset
open scoped ComplexConjugate
variable {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι]
variable (χ : Character p) (v : ι → ZMod p)

noncomputable def powerMass (η : ZMod p) : ℝ := ‖∑ i, χ.val (η * v i)‖^2

theorem pair_phase (η : ZMod p) :
    (∑ i, ∑ j, χ.val (η*(v i-v j))) = (powerMass χ v η : ℂ) := by
  classical
  change _ = ((‖∑ i, χ.val (η*v i)‖^2 : ℝ) : ℂ)
  rw [Complex.sq_norm, ← Complex.mul_conj]
  rw [map_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl; intro j _
  rw [mul_sub, sub_eq_add_neg, χ.add, χ.conj_neg]

theorem power_total (hv : Function.Injective v) :
    ∑ η, powerMass χ v η = (p:ℝ) * Fintype.card ι := by
  classical
  have h : (∑ η, (powerMass χ v η : ℂ)) = (p:ℂ)*Fintype.card ι := by
    simp_rw [← pair_phase]
    calc
      _ = ∑ i, ∑ j, ∑ η : ZMod p, χ.val ((v i-v j)*η) := by
        conv_lhs => rw [sum_comm]
        apply sum_congr rfl; intro i _
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun η _ => by rw [mul_comm]
      _ = _ := by simp_rw [χ.orth]; simp [sub_eq_zero, hv.eq_iff, mul_comm]
  exact_mod_cast h

theorem sampled_wave (c : ZMod p → ℂ) (x : ZMod p) :
    (∑ i, ∑ j, wave χ c (x+(v i-v j))) =
      ∑ η, (c η * χ.val (η*x)) * (powerMass χ v η : ℂ) := by
  classical
  simp only [wave, mul_add, χ.add]
  calc
    _ = ∑ η, ∑ i, ∑ j, c η*(χ.val (η*x)*χ.val (η*(v i-v j))) := by
      calc
        _ = ∑ i, ∑ η, ∑ j, c η*(χ.val (η*x)*χ.val (η*(v i-v j))) :=
          sum_congr rfl fun _ _ => sum_comm
        _ = _ := sum_comm
    _ = _ := by
      apply sum_congr rfl; intro η _
      rw [← pair_phase, mul_sum]
      apply sum_congr rfl; intro i _
      simp only [mul_sum, mul_assoc]

theorem sampled_wave_bound (hv : Function.Injective v) (c : ZMod p → ℂ) (x : ZMod p)
    (s : ℝ) (hs : ∀ η, ‖c η‖ ≤ s) :
    ‖∑ i, ∑ j, wave χ c (x+(v i-v j))‖ ≤ s*(p*Fintype.card ι) := by
  rw [sampled_wave]
  calc
    _ ≤ ∑ η, ‖(c η*χ.val (η*x))*(powerMass χ v η:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ η, s*powerMass χ v η := by
      apply sum_le_sum; intro η _
      have hn : 0 ≤ powerMass χ v η := sq_nonneg _
      simp only [Complex.norm_mul, χ.norm_one, mul_one, Complex.norm_of_nonneg hn]
      exact mul_le_mul_of_nonneg_right (hs η) hn
    _ = _ := by rw [← mul_sum, power_total χ v hv]

noncomputable def pairCount (F G H : ZMod p → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ x, F x * G (x+(v i-v j)) * H (x+2*(v i-v j))

theorem pair_fourier (F G H : ZMod p → ℂ) :
    pairCount v F G H =
    ∑ η, ((p:ℂ)⁻¹ * phaseForm χ (-η) F G H) * (powerMass χ v η : ℂ) := by
  classical
  let P := fun d : ZMod p => ∑ x, F x * G (x+d) * H (x+2*d)
  have he (η : ZMod p) : hat χ P η = (p:ℂ)⁻¹ * phaseForm χ (-η) F G H := by
    unfold hat phaseForm P
    simp only [sum_mul, neg_mul]
    rw [sum_comm]
  have h := sampled_wave χ v (hat χ P) 0
  simpa only [zero_add, inversion, mul_zero, χ.zero, mul_one, he, pairCount, P] using h

end Erdos142Fourier
