import EmpiricalIndicator
namespace LTS142.Rounding
open Finset Erdos142Fourier
open scoped ComplexConjugate
variable {p : ℕ} [NeZero p] (χ : Character p)

theorem center_product (ω : ZMod p → Bool) (hm : |empirical ω|≤1) (x y : ZMod p) :
    |outcome ω x*outcome ω y-4*balanced (selected ω) x*balanced (selected ω) y|≤3*|empirical ω| := by
  let m := empirical ω
  have shape : outcome ω x*outcome ω y-4*balanced (selected ω) x*balanced (selected ω) y=
      m*(outcome ω x+outcome ω y-m) := by
    rw [show 4*balanced (selected ω) x*balanced (selected ω) y=
        (2*balanced (selected ω) x)*(2*balanced (selected ω) y) by ring,center_point,center_point]
    dsimp [m]; ring
  rw [shape,abs_mul]
  have upper := (abs_sub _ _).trans (add_le_add_right (abs_add_le (outcome ω x) (outcome ω y)) |m|)
  have sx : |outcome ω x|=1 := sign_abs _
  have sy : |outcome ω y|=1 := sign_abs _
  rw [sx,sy] at upper
  have hh : |outcome ω x+outcome ω y-m|≤3 := by rw [abs_sub_comm]; change |m|≤1 at hm; linarith only [upper,hm]
  simpa [mul_comm,m] using mul_le_mul_of_nonneg_left hh (abs_nonneg m)

theorem D_center (ω : ZMod p → Bool) (hm : |empirical ω|≤1) (h v : ZMod p) :
    ‖D χ (outcome ω) h v-4*D χ (balanced (selected ω)) h v‖≤3*p*|empirical ω| := by
  simp only [D,LTS142.Quadratic.derivative,mul_sum,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc _ ≤ ∑ _x : ZMod p, 3*|empirical ω| := by
         apply sum_le_sum; intro x _
         simp only [Complex.conj_ofReal]
         rw [show (outcome ω x:ℂ)*(outcome ω (x+h):ℂ)*χ.val (v*x)-
            4*((balanced (selected ω) x:ℂ)*(balanced (selected ω) (x+h):ℂ)*χ.val (v*x))=
            ((outcome ω x*outcome ω (x+h)-4*balanced (selected ω) x*balanced (selected ω) (x+h):ℝ):ℂ)*χ.val (v*x) by push_cast; ring]
         simpa only [norm_mul,χ.norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs] using center_product ω hm x (x+h)
       _ = _ := by simp; ring

theorem energy_center (ω : ZMod p → Bool) (hm : |empirical ω|≤1) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) :
    energy χ (outcome ω) H ξ≤32*energy χ (balanced (selected ω)) H ξ+18*(p:ℝ)^3*|empirical ω|^2 := by
  have row (h : ZMod p) : ‖D χ (outcome ω) h (ξ h)‖^2≤32*‖D χ (balanced (selected ω)) h (ξ h)‖^2+18*(p:ℝ)^2*|empirical ω|^2 := by
    let a := ‖D χ (balanced (selected ω)) h (ξ h)‖
    let b := (p:ℝ)*|empirical ω|
    have hbound := norm_le_insert' (D χ (outcome ω) h (ξ h)) (4*D χ (balanced (selected ω)) h (ξ h))
    rw [norm_mul,Complex.norm_ofNat] at hbound
    have lim : ‖D χ (outcome ω) h (ξ h)‖≤4*a+3*b := by
      dsimp [a,b]; linarith only [hbound,D_center χ ω hm h (ξ h)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) lim 2
    change _≤32*a^2+_
    nlinarith only [hsq,sq_nonneg (4*a-3*b),show b^2=(p:ℝ)^2*|empirical ω|^2 by dsimp [b]; ring]
  have total := sum_le_sum (s:=H) (fun h _ => row h)
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at total
  have hcard : (H.card:ℝ)≤p := by exact_mod_cast (show H.card≤p by simpa using H.card_le_univ)
  apply total.trans
  have step := mul_le_mul_of_nonneg_right hcard (show 0≤18*(p:ℝ)^2*|empirical ω|^2 by positivity)
  unfold energy; linarith only [show (H.card:ℝ)*(18*(p:ℝ)^2*|empirical ω|^2)≤18*(p:ℝ)^3*|empirical ω|^2 by nlinarith only [step]]
end LTS142.Rounding
