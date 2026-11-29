import DigitShift

namespace LTS142.DigitBox
open Finset Erdos142Fourier LTS142.Quadratic
variable {p : ℕ} [NeZero p] (χ : Character p)

noncomputable def entry (M : ℕ) (a b : ZMod p) (u v : ℕ) : ℂ :=
  χ.val ((M:ZMod p)*(v:ZMod p)^2-a*(place M u v)^2-b*place M u v)

noncomputable def coefficient (m : ℕ) (a b : ZMod p) : ℂ :=
  ∑ u∈range m, ∑ v∈range m, entry χ (4*m) a b u v

theorem coeff_is_hat (m : ℕ) (a b : ZMod p) :
    (p:ℂ)*hat χ (twist χ a (signal χ m)) b=coefficient χ m a b := by
  have hp : (p:ℂ)≠0 := by exact_mod_cast NeZero.ne p
  unfold hat; rw [←mul_assoc,mul_inv_cancel₀ hp,one_mul]
  simp only [twist,mul_assoc]
  rw [sum_signal]
  unfold coefficient; rw [grid,sum_product]
  apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
  simp only [localPhase,entry,←χ.add]
  congr 1; ring

theorem shifted_entry (M : ℕ) (a b : ZMod p) (u v r s : ℕ) :
    entry χ M a b (u+r) (v+s)=
    χ.val ((M:ZMod p)*(s:ZMod p)^2-a*(place M r s)^2-b*place M r s)*
      entry χ M a (b+2*a*place M r s-2*(s:ZMod p)) u v*
      χ.val (-(2*(s:ZMod p)*(u:ZMod p))) := by
  unfold entry place; simp only [←χ.add]; congr 1; push_cast; ring

theorem phase_loss (s u m : ℕ) (hu : u<m) :
    ‖χ.val (-(2*(s:ZMod p)*(u:ZMod p)))-1‖≤(2*s*m:ℝ)*‖χ.val 1-1‖ := by
  have z := nat_phase χ (2*s*u)
  rw [←χ.conj_neg]
  have e (x : ℂ) : ‖(starRingEnd ℂ) x-1‖=‖x-1‖ := by
    simpa only [map_sub,map_one] using Complex.norm_conj (x-1)
  rw [e]; push_cast at z
  exact z.trans (mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _))

theorem shift_coefficient (m r s : ℕ) (a b : ZMod p) :
    ‖coefficient χ m a b‖≤‖coefficient χ m a (b+2*a*place (4*m) r s-2*(s:ZMod p))‖+
      2*m*(r+s:ℝ)+(m:ℝ)^2*(2*s*m)*‖χ.val 1-1‖ := by
  let M := 4*m
  let c := χ.val ((M:ZMod p)*(s:ZMod p)^2-a*(place M r s)^2-b*place M r s)
  let b' := b+2*a*place M r s-2*(s:ZMod p)
  let T := ∑ i∈range m, ∑ j∈range m, entry χ M a b (i+r) (j+s)
  have E := shift_grid_bound (entry χ M a b) (fun i j => (χ.norm_one _).le) m r s
  change ‖T-coefficient χ m a b‖≤_ at E
  have J : ‖T-c*coefficient χ m a b'‖≤(m:ℝ)^2*(2*s*m)*‖χ.val 1-1‖ := by
    dsimp only [T,coefficient]; simp only [mul_sum,←sum_sub_distrib]
    have bd {u : ℕ} (hu : u∈range m) (v : ℕ) :
        ‖entry χ M a b (u+r) (v+s)-c*entry χ M a b' u v‖≤(2*s*m:ℝ)*‖χ.val 1-1‖ := by
      rw [shifted_entry]; change ‖(c*entry χ M a b' u v)*_-c*entry χ M a b' u v‖≤_
      rw [←mul_sub_one, norm_mul,norm_mul,show ‖c‖=1 from χ.norm_one _,show ‖entry χ M a b' u v‖=1 from χ.norm_one _]
      simpa only [one_mul] using phase_loss χ s u m (mem_range.mp hu)
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ u∈range m, ∑ _v∈range m, (2*s*m:ℝ)*‖χ.val 1-1‖ := by
        apply sum_le_sum; intro u hu; exact (norm_sum_le _ _).trans (sum_le_sum (fun v _ => bd hu v))
      _ = _ := by simp; ring
  have h1 := norm_sub_norm_le T (c*coefficient χ m a b')
  rw [norm_mul,show ‖c‖=1 from χ.norm_one _,one_mul] at h1
  have h2 := norm_sub_norm_le (coefficient χ m a b) T
  rw [norm_sub_rev] at h2
  change ‖coefficient χ m a b‖≤‖coefficient χ m a b'‖+_+_
  linarith only [E,J,h1,h2]

end LTS142.DigitBox
