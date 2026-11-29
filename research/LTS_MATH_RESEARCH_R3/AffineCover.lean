import QuadraticStripes

namespace LTS142.Quadratic
open Finset Erdos142Fourier
variable {p : ℕ} [NeZero p] (χ : Character p)

theorem twist_power {f : ZMod p → ℂ} (hf : ∀ x, ‖f x‖≤1) (a : ZMod p) :
    (∑ i, ‖hat χ (twist χ a f) i‖^2)≤1 := by
  have h := parseval χ (twist χ a f)
  simp only [twist_norm] at h
  have b := sum_le_sum (s:=(univ:Finset (ZMod p))) (f:=fun x => ‖f x‖^2) (g:=fun _ => (1:ℝ))
    (fun x _ => by simpa using pow_le_pow_left₀ (norm_nonneg _) (hf x) 2)
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] at b
  have pp : 0<(p:ℝ) := by exact_mod_cast NeZero.pos p
  rw [h] at b
  exact (mul_le_mul_iff_right₀ pp).mp (b.trans_eq (mul_one _).symm)

theorem stripe_cap {f : ZMod p → ℂ} (hf : ∀ x, ‖f x‖≤1) (a b : ZMod p) {Q : ℝ}
    (weak : ∀ j, ‖hat χ (twist χ a f) j‖^2≤Q) :
    (∑ h, ‖derivative χ f h (2*a*h+b)‖^2)≤(p:ℝ)^3*Q := by
  rw [affine_stripe]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hQ : 0≤Q := (sq_nonneg _).trans (weak 0)
  have bound := sum_le_sum (s:=(univ:Finset (ZMod p))) (fun i _ =>
    mul_le_mul_of_nonneg_right (weak (i-b)) (sq_nonneg ‖hat χ (twist χ a f) i‖))
  rw [←mul_sum] at bound
  exact bound.trans ((mul_le_mul_of_nonneg_left (twist_power χ hf a) hQ).trans_eq (mul_one _))

noncomputable def covered (L : Finset (ZMod p × ZMod p)) (ξ : ZMod p → ZMod p) : Finset (ZMod p) :=
  univ.filter fun h => ∃ q∈L, ξ h=2*q.1*h+q.2

/-- A union of r affine lines carries at most rQ times the normalized
ambiguity mass when the global squared quadratic correlations are ≤Q. -/
theorem cover_cap {f : ZMod p → ℂ} (hf : ∀ x, ‖f x‖≤1) (L : Finset (ZMod p × ZMod p))
    (ξ : ZMod p → ZMod p) {Q : ℝ} (weak : ∀ q∈L, ∀ j, ‖hat χ (twist χ q.1 f) j‖^2≤Q) :
    (∑ h ∈ covered L ξ, ‖derivative χ f h (ξ h)‖^2)≤L.card*((p:ℝ)^3*Q) := by
  classical
  let w (q : ZMod p × ZMod p) (h : ZMod p) := ‖derivative χ f h (2*q.1*h+q.2)‖^2
  have cap (q : ZMod p × ZMod p) (hq : q∈L) :
      (∑ h ∈ covered L ξ, w q h)≤(p:ℝ)^3*Q := by
    have sub := sum_le_sum_of_subset_of_nonneg (s:=covered L ξ) (t:=univ) (f:=w q)
      (subset_univ _) (fun _ _ _ => sq_nonneg _)
    exact sub.trans (stripe_cap χ hf q.1 q.2 (weak q hq))
  calc
    _ ≤ ∑ h ∈ covered L ξ, ∑ q∈L, w q h := by
      apply sum_le_sum; intro h hh
      obtain ⟨q,hq,eq⟩ := (mem_filter.mp hh).2
      rw [eq]; exact single_le_sum (f:=fun i => w i h) (fun i _ => sq_nonneg _) hq
    _ = ∑ q ∈ L, ∑ h ∈ covered L ξ, w q h := sum_comm
    _ ≤ ∑ _q ∈ L, ((p:ℝ)^3*Q) := sum_le_sum cap
    _ = _ := by simp

theorem residual_mass {f : ZMod p → ℂ} (hf : ∀ x, ‖f x‖≤1) (L : Finset (ZMod p × ZMod p))
    (ξ : ZMod p → ZMod p) {Q δ : ℝ} (weak : ∀ q∈L, ∀ j, ‖hat χ (twist χ q.1 f) j‖^2≤Q)
    (mass : (p:ℝ)^3*δ≤∑ h, ‖derivative χ f h (ξ h)‖^2) :
    (p:ℝ)^3*(δ-L.card*Q)≤∑ h ∈ (covered L ξ)ᶜ, ‖derivative χ f h (ξ h)‖^2 := by
  have cap := cover_cap χ hf L ξ weak
  have part := sum_add_sum_compl (covered L ξ) (fun h => ‖derivative χ f h (ξ h)‖^2)
  nlinarith only [cap,mass,part]

end LTS142.Quadratic
