import BernoulliSigns
namespace LTS142.Rounding
open Finset Erdos142Fourier LTS142.Quadratic
open scoped ComplexConjugate
variable {p : ℕ} [NeZero p] (χ : Character p)
noncomputable def D (f : ZMod p → ℝ) (h v : ZMod p) := derivative χ (fun x => (f x:ℂ)) h v
noncomputable def energy (f : ZMod p → ℝ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) :=
    ∑ h∈H, ‖D χ f h (ξ h)‖^2
def outcome (ω : ZMod p → Bool) (x : ZMod p) := sign (ω x)

theorem D_re (f : ZMod p → ℝ) (h v : ZMod p) :
    (D χ f h v).re=∑ x, (χ.val (v*x)).re*(f x*f (x+h)) := by
  simp [D,derivative,Complex.mul_re,mul_comm]
theorem D_im (f : ZMod p → ℝ) (h v : ZMod p) :
    (D χ f h v).im=∑ x, (χ.val (v*x)).im*(f x*f (x+h)) := by
  simp [D,derivative,Complex.mul_im,mul_comm]

theorem avg_scale {I : Type} [Fintype I] [DecidableEq I] (g : I → ℝ) (c : ℝ) (F : (I → Bool) → ℝ) :
    avg g (fun ω => c*F ω)=c*avg g F := by simp only [avg,mul_left_comm (law g _) c,←mul_sum]

theorem D_expectation (g : ZMod p → ℝ) {h : ZMod p} (hn : h≠0) (v : ZMod p) :
    (avg g (fun ω => (D χ (outcome ω) h v).re)=(D χ g h v).re) ∧
    (avg g (fun ω => (D χ (outcome ω) h v).im)=(D χ g h v).im) := by
  have pair (x : ZMod p) : avg g (fun ω => outcome ω x*outcome ω (x+h))=g x*g (x+h) :=
    pair_expectation g (by intro e; apply hn; linear_combination -e)
  constructor
  · simp_rw [D_re]; rw [avg_sum]; simp_rw [avg_scale,pair]
  · simp_rw [D_im]; rw [avg_sum]; simp_rw [avg_scale,pair]

theorem avg_sq {I : Type} [Fintype I] [DecidableEq I] {g : I → ℝ} (hg : ∀ x, |g x|≤1)
    (F : (I → Bool) → ℝ) : (avg g F)^2≤avg g (fun ω => (F ω)^2) := by
  let m := avg g F
  have b := avg_mono hg (F:=fun ω => 2*m*F ω) (G:=fun ω => (F ω)^2+m^2)
    (fun ω => by nlinarith only [sq_nonneg (F ω-m)])
  rw [avg_scale] at b
  have eq : (avg g fun ω => (F ω)^2+m^2)=avg g (fun ω => (F ω)^2)+m^2 := by
    simp only [avg,mul_add,sum_add_distrib,←sum_mul,law_total,one_mul]
  rw [eq] at b; change 2*m*m≤_ at b; change m^2≤_; nlinarith only [b]

theorem energy_expectation {g : ZMod p → ℝ} (hg : ∀ x, |g x|≤1) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p)
    (hn : 0∉H) : energy χ g H ξ≤avg g (fun ω => energy χ (outcome ω) H ξ) := by
  unfold energy; rw [avg_sum]; apply sum_le_sum; intro h hh
  obtain ⟨hr,hi⟩ := D_expectation χ g (fun e => hn (e ▸ hh)) (ξ h)
  have re := avg_sq hg (fun ω => (D χ (outcome ω) h (ξ h)).re)
  have im := avg_sq hg (fun ω => (D χ (outcome ω) h (ξ h)).im)
  rw [hr] at re; rw [hi] at im
  have formula (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  simp_rw [formula]
  have eq {F G : ((ZMod p → Bool) → ℝ)} : avg g (fun ω => F ω+G ω)=avg g F+avg g G := by
    simp only [avg,mul_add,sum_add_distrib]
  rw [eq]; exact add_le_add re im

theorem D_bound {f : ZMod p → ℝ} (hf : ∀ x, |f x|≤1) (h v : ZMod p) : ‖D χ f h v‖≤p := by
  apply (norm_sum_le _ _).trans
  calc _ ≤ ∑ _x : ZMod p, (1:ℝ) := by
         apply sum_le_sum; intro x _
         simp only [norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,χ.norm_one,mul_one]
         simpa using mul_le_mul (hf x) (hf (x+h)) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
       _ = _ := by simp

theorem energy_bound {f : ZMod p → ℝ} (hf : ∀ x, |f x|≤1) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) :
    energy χ f H ξ≤(p:ℝ)^3 := by
  have hh : (H.card:ℝ)≤p := by exact_mod_cast (show H.card≤p by simpa using H.card_le_univ)
  calc _ ≤ ∑ _h∈H, (p:ℝ)^2 := sum_le_sum fun h _ => pow_le_pow_left₀ (norm_nonneg _) (D_bound χ hf h _) 2
       _ = (H.card:ℝ)*p^2 := by simp
       _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (p:ℝ))]
end LTS142.Rounding
