import BernoulliSigns

namespace LTS142.Rounding
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def noise (g : I → ℝ) (u : I → ℝ) (ω : I → Bool) := ∑ i, u i*(sign (ω i)-g i)

theorem mgf_local {g u : I → ℝ} (hg : ∀ i, |g i|≤1) (hu : ∀ i, |u i|≤1)
    {tScale : ℝ} (hl : 0≤tScale) (hl' : tScale≤1/2) (i : I) :
    (∑ b, weight g i b*Real.exp (tScale*u i*(sign b-g i)))≤Real.exp (4*tScale^2) := by
  let Y (b : Bool) := u i*(sign b-g i)
  have yabs (b : Bool) : |Y b|≤2 := by
    unfold Y; rw [abs_mul]
    have bound := (abs_sub _ _).trans (add_le_add (sign_abs b).le (hg i))
    nlinarith only [mul_le_mul (hu i) bound (abs_nonneg _) (by norm_num : (0:ℝ)≤1)]
  have elem (b : Bool) : Real.exp (tScale*Y b)≤1+tScale*Y b+4*tScale^2 := by
    have x : |tScale*Y b|≤2*tScale := by rw [abs_mul,abs_of_nonneg hl,mul_comm]; gcongr; exact yabs b
    have norm : ‖tScale*Y b‖≤1 := by rw [Real.norm_eq_abs]; linarith
    have ex := Real.norm_exp_sub_one_sub_id_le norm
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at ex
    have z := (le_abs_self _).trans ex
    nlinarith only [z,pow_le_pow_left₀ (abs_nonneg _) x 2]
  have mean : (∑ b, weight g i b*Y b)=0 := by
    simp [Fintype.sum_bool,Y,weight,sign]; ring
  have step := sum_le_sum (s:=univ) (fun b _ => mul_le_mul_of_nonneg_left (elem b) (weight_pos hg i b))
  have eval : (∑ b, weight g i b*(1+tScale*Y b+4*tScale^2))=1+4*tScale^2 := by
    simp_rw [mul_add,mul_one,sum_add_distrib,mul_left_comm (weight g i _) tScale,←mul_sum,←sum_mul,mean,weight_sum]
    ring
  simp only [mul_assoc] at step ⊢
  change (∑ b, weight g i b*Real.exp (tScale*Y b))≤_
  exact (step.trans_eq eval).trans (by linarith only [Real.add_one_le_exp (4*tScale^2)])

theorem mgf {g u : I → ℝ} (hg : ∀ i, |g i|≤1) (hu : ∀ i, |u i|≤1)
    {tScale : ℝ} (hl : 0≤tScale) (hl' : tScale≤1/2) :
    avg g (fun ω => Real.exp (tScale*noise g u ω))≤Real.exp ((Fintype.card I:ℝ)*(4*tScale^2)) := by
  have shape (ω : I → Bool) : Real.exp (tScale*noise g u ω)=
      ∏ i, Real.exp (tScale*u i*(sign (ω i)-g i)) := by
    rw [noise,mul_sum,Real.exp_sum]; apply prod_congr rfl; intro i _; congr 1; ring
  simp_rw [shape]; rw [product_mean g (fun i b => Real.exp (tScale*u i*(sign b-g i)))]
  have le := prod_le_prod (s:=univ) (fun i _ => sum_nonneg (fun b _ => mul_nonneg (weight_pos hg i b) (Real.exp_pos _).le))
    (fun i _ => mgf_local hg hu hl hl' i)
  simpa [Real.exp_nat_mul] using le

noncomputable def prob (g : I → ℝ) (P : (I → Bool) → Prop) : ℝ := by
  classical
  exact ∑ ω∈univ.filter P, law g ω

theorem tail {g u : I → ℝ} (hg : ∀ i, |g i|≤1) (hu : ∀ i, |u i|≤1)
    {e : ℝ} (he : 0<e) (he' : e≤1) :
    prob g (fun ω => e*Fintype.card I≤noise g u ω)≤Real.exp (-(Fintype.card I:ℝ)*e^2/16) := by
  classical
  let tScale := e/8
  have hl : 0<tScale := by dsimp [tScale]; positivity
  have upper := mgf hg hu hl.le (by dsimp [tScale]; linarith : tScale≤1/2)
  let S := univ.filter (fun ω => e*Fintype.card I≤noise g u ω)
  let T := Real.exp (tScale*(e*Fintype.card I))
  have sm := sum_le_sum (s:=S) (fun ω h => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp h).2 hl.le)) (law_pos hg ω))
  have sub := sum_le_sum_of_subset_of_nonneg (f:=fun ω => law g ω*Real.exp (tScale*noise g u ω))
    (subset_univ S) (fun ω _ _ => mul_nonneg (law_pos hg ω) (Real.exp_pos _).le)
  have cap := (sm.trans sub).trans upper
  rw [←sum_mul] at cap
  change prob g _ * T≤_ at cap
  have z := (le_div_iff₀ (Real.exp_pos _)).mpr cap
  dsimp only [T,tScale] at z
  rwa [←Real.exp_sub,show (Fintype.card I:ℝ)*(4*(e/8)^2)-(e/8)*(e*Fintype.card I)=-(Fintype.card I:ℝ)*e^2/16 by ring] at z

end LTS142.Rounding
