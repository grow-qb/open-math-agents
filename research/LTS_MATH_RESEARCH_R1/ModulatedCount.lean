import FiniteSpectrum

/-! Fourier expansion of the cyclic 3AP form with a character in the signed
step. The normalization of the spatial double sum is kept explicit. -/
namespace Erdos142Fourier
open Finset

variable {p : ℕ} [NeZero p] (χ : Character p)

noncomputable def phaseForm (η : ZMod p) (F G H : ZMod p → ℂ) : ℂ :=
  ∑ x, ∑ d, F x * G (x+d) * H (x+2*d) * χ.val (η*d)

private theorem rotate {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) :
    (∑ x, ∑ d, ∑ j, f x d j) = ∑ j, ∑ x, ∑ d, f x d j := by
  calc
    _ = ∑ x, ∑ j, ∑ d, f x d j := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

private theorem slot1 {ι : Type*} [Fintype ι] (η : ZMod p) (F : ι → ZMod p → ℂ)
    (G H : ZMod p → ℂ) :
    phaseForm χ η (fun x => ∑ i, F i x) G H = ∑ i, phaseForm χ η (F i) G H := by
  simp only [phaseForm, sum_mul]
  exact rotate _

private theorem slot2 {ι : Type*} [Fintype ι] (η : ZMod p) (F : ZMod p → ℂ)
    (G : ι → ZMod p → ℂ) (H : ZMod p → ℂ) :
    phaseForm χ η F (fun x => ∑ i, G i x) H = ∑ i, phaseForm χ η F (G i) H := by
  simp only [phaseForm, mul_sum, sum_mul]
  exact rotate _

private theorem slot3 {ι : Type*} [Fintype ι] (η : ZMod p) (F G : ZMod p → ℂ)
    (H : ι → ZMod p → ℂ) :
    phaseForm χ η F G (fun x => ∑ i, H i x) = ∑ i, phaseForm χ η F G (H i) := by
  simp only [phaseForm, mul_sum, sum_mul]
  exact rotate _

theorem phase_modes (η i j k : ZMod p) (a b c : ℂ) :
    phaseForm χ η (fun x => a*χ.val (i*x)) (fun x => b*χ.val (j*x))
      (fun x => c*χ.val (k*x)) =
      if j= -(2*k+η) then (if i= -(j+k) then (p:ℂ)^2*a*b*c else 0) else 0 := by
  classical
  calc
    _ = (a*b*c) * ((∑ x, χ.val ((i+j+k)*x)) * ∑ d, χ.val ((j+2*k+η)*d)) := by
      unfold phaseForm
      rw [sum_mul]
      simp only [mul_sum]
      apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro d _
      simp only [mul_add, add_mul, χ.add]
      rw [show k*(2*d) = (2*k)*d by ring]
      ring
    _ = _ := by
      rw [χ.orth, χ.orth]
      simp only [add_assoc i j k, add_assoc j (2*k) η, add_eq_zero_iff_eq_neg]
      split <;> split <;> simp_all <;> ring

theorem phase_waves (η : ZMod p) (a b c : ZMod p → ℂ) :
    phaseForm χ η (wave χ a) (wave χ b) (wave χ c) =
    (p:ℂ)^2 * ∑ k, a (k+η)*b (-(2*k+η))*c k := by
  classical
  unfold wave
  rw [slot3]
  simp_rw [slot2, slot1, phase_modes]
  simp only [sum_ite_eq', mem_univ, if_true, sum_ite_irrel, sum_const_zero]
  have hj (k : ZMod p) : -k+(2*k+η) = k+η := by ring
  simp [mul_sum, mul_assoc, hj]

theorem phase_fourier (η : ZMod p) (F G H : ZMod p → ℂ) :
    phaseForm χ η F G H =
      (p:ℂ)^2 * ∑ k, hat χ F (k+η)*hat χ G (-(2*k+η))*hat χ H k := by
  simpa only [funext (inversion χ F), funext (inversion χ G), funext (inversion χ H)]
    using phase_waves χ η (hat χ F) (hat χ G) (hat χ H)

end Erdos142Fourier
