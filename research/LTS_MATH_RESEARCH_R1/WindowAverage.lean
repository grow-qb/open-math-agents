import PairKernel
import DirectModel

namespace Erdos142Window
open Finset Erdos142Fourier
variable {p m : ℕ} [NeZero p]

noncomputable def average (v : Fin m → ZMod p) (a : ZMod p → ℝ) (x : ZMod p) : ℝ :=
  (∑ i, ∑ j, a (x+(v i-v j))) / (m:ℝ)^2

omit [NeZero p] in
theorem average_nonneg (v : Fin m → ZMod p) (a : ZMod p → ℝ) (ha : ∀ x, 0≤a x)
    (x : ZMod p) : 0 ≤ average v a x :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ha _) (sq_nonneg _)

theorem average_sum (hm : 0<m) (v : Fin m → ZMod p) (a : ZMod p → ℝ) :
    ∑ x, average v a x = ∑ x, a x := by
  have hr (i j : Fin m) : ∑ x, a (x+(v i-v j)) = ∑ x, a x :=
    Equiv.sum_comp (Equiv.addRight _) a
  unfold average
  simp only [div_eq_mul_inv, ← sum_mul]
  conv_lhs => rw [sum_comm]
  have h : (∑ i, ∑ x, ∑ j, a (x+(v i-v j))) = ∑ i, ∑ j, ∑ x, a (x+(v i-v j)) :=
    sum_congr rfl fun _ _ => sum_comm
  rw [h]
  simp only [hr, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

omit [NeZero p] in
theorem close_to_average (hm : 0<m) (v : Fin m → ZMod p) (a M : ZMod p → ℝ)
    (x t : ZMod p) (η ε : ℝ)
    (osc : ∀ i j, |M (x+t)-M (x+(v i-v j))| ≤ η)
    (residual : |∑ i, ∑ j, (a (x+(v i-v j))-M (x+(v i-v j)))| ≤ (m:ℝ)^2*ε) :
    |M (x+t)-average v a x| ≤ η+ε := by
  have hn : 0 < (m : ℝ) := by exact_mod_cast hm
  let K := fun i j : Fin m => M (x+t)-M (x+(v i-v j))
  have hlo : (∑ i, ∑ j, -η) ≤ ∑ i, ∑ j, K i j :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => (abs_le.mp (osc i j)).1
  have hhi : (∑ i, ∑ j, K i j) ≤ ∑ i, ∑ j, η :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => (abs_le.mp (osc i j)).2
  simp only [K, sum_sub_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hlo hhi
  simp only [sum_sub_distrib] at residual
  obtain ⟨hl,hu⟩ := abs_le.mp residual
  apply abs_le.mpr
  unfold average
  constructor <;> field_simp <;> nlinarith only [hlo,hhi,hl,hu]

theorem window_residual (χ : Character p) (v : Fin m → ZMod p) (hv : Function.Injective v)
    (a M : ZMod p → ℝ) (c : ZMod p → ℂ) (s : ℝ) (hc : ∀ j, ‖c j‖ ≤ s)
    (hid : ∀ x, ((a x-M x : ℝ):ℂ) = wave χ c x) (x : ZMod p) :
    |∑ i, ∑ j, (a (x+(v i-v j))-M (x+(v i-v j)))| ≤ s*(p*m) := by
  have h := sampled_wave_bound χ v hv c x s hc
  simp only [← hid,← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, Fintype.card_fin] at h
  exact h

/-- One lower bound for each signed step, summed with its exact pair
multiplicity. The output counts pairs of indices before division by m. -/
theorem pair_model_lower (v : Fin m → ZMod p) (M B : ZMod p → ℝ)
    (bad : Finset (ZMod p)) (α δ : ℝ) (ha : 0≤α) (hd : 0≤δ) (had : α≤4*δ)
    (hB : ∀ x, 0≤B x) (hmean : ∑ x, B x = (p:ℝ)*δ)
    (hedge : (bad.card:ℝ) ≤ 6/10^9*p)
    (hclose : ∀ (i j : Fin m) (x : ZMod p),
      let E := if x∈bad then 2*α else α/1000
      |M x-B x|≤E ∧ |M (x+(v i-v j))-B x|≤E ∧ |M (x+2*(v i-v j))-B x|≤E) :
    (m:ℝ)^2 * (p*δ^3/10) ≤ ∑ i, ∑ j, ∑ x, M x*M (x+(v i-v j))*M (x+2*(v i-v j)) := by
  have h (i j : Fin m) := Erdos142Direct.model_average_bound bad B M
    (fun x => M (x+(v i-v j))) (fun x => M (x+2*(v i-v j))) α δ ha hd had hB
    (by simpa only [ZMod.card] using hmean) (by simpa only [ZMod.card] using hedge) (hclose i j)
  have ht := sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ =>
    sum_le_sum (s := (univ : Finset (Fin m))) (fun j _ => h i j))
  simpa only [ZMod.card,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_two,mul_assoc] using ht

end Erdos142Window
