import ThreeLayerInterval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

namespace LTS142.ThreeLayer
open Real

theorem rounded_radix (N n : ℕ) (hN : 0<N) (hn : 0<n) :
    ∃ b : ℕ, 8*N≤(6144*(b+1))^(n+n) ∧
      6144*((b:ℝ)+1)≤13000*exp (log (8*(N:ℝ))/(2*n)) := by
  let u := exp (log (8*(N:ℝ))/(2*n))
  let b := ⌈u/6144⌉₊
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hL : 0≤log (8*(N:ℝ)) := log_nonneg (by exact_mod_cast (show 1≤8*N by omega))
  have hu : 1≤u := one_le_exp (div_nonneg hL (by positivity))
  have hlo : u/6144≤(b:ℝ) := Nat.le_ceil _
  have hhi : (b:ℝ)<u/6144+1 := Nat.ceil_lt_add_one (by positivity)
  have hpow : u^(n+n)=8*(N:ℝ) := by
    dsimp [u]
    rw [← exp_nat_mul,Nat.cast_add,show ((n:ℝ)+n)*(log (8*(N:ℝ))/(2*n))=log (8*(N:ℝ)) by field_simp; ring,
      exp_log (by positivity)]
  refine ⟨b,?_,by linarith⟩
  have hwidth : u≤6144*((b:ℝ)+1) := by linarith
  have := pow_le_pow_left₀ (by linarith : 0≤u) hwidth (n+n)
  rw [hpow] at this
  exact_mod_cast this

theorem dimension_bound (N n : ℕ) (hN : 0<N) (hn : 0<n) :
    (N:ℝ) ≤ 21000000000000000000*(n:ℝ)*
      exp ((n:ℝ)*log (1572864/460033)+log (8*(N:ℝ))/n)*Set.IsAPOfLengthFree.maxCard 3 N := by
  obtain ⟨b,hpow,hb⟩ := rounded_radix N n hN hn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let n := d+1
  let u := exp (log (8*(N:ℝ))/(2*n))
  let r : ℝ := Set.IsAPOfLengthFree.maxCard 3 N
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hu : 1≤u := one_le_exp (div_nonneg
    (log_nonneg (by exact_mod_cast (show 1≤8*N by omega))) (by positivity))
  have hB : (6144*((b:ℝ)+1))^2≤(13000*u)^2 := pow_le_pow_left₀ (by positivity) hb 2
  have hu₂ : 1≤u^2 := by nlinarith only [hu,sq_nonneg (u-1)]
  have hnu : 1≤(n:ℝ)*u^2 := one_le_mul_of_one_le_of_one_le hn' hu₂
  have hbands : 120795955328*(n:ℝ)*(6144*((b:ℝ)+1))^2+1≤21000000000000000000*(n:ℝ)*u^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hB (show 0≤120795955328*(n:ℝ) by positivity),hnu]
  have hc : (N:ℝ)*460033^n≤1572864^n*(120795955328*(n:ℝ)*(6144*((b:ℝ)+1))^2+1)*r := by
    dsimp only [r,n]
    exact_mod_cast radix_interval_bound N b d hpow
  have hdiv : (N:ℝ)≤(1572864/460033:ℝ)^n*(120795955328*(n:ℝ)*(6144*((b:ℝ)+1))^2+1)*r := by
    rw [div_pow]
    apply (le_div_iff₀ (show 0<(460033:ℝ)^n by positivity)).2 at hc
    calc
      _ ≤ _ := hc
      _ = _ := by ring
  have hr : 0≤r := Nat.cast_nonneg _
  have h₁ : exp ((n:ℝ)*log (1572864/460033))=(1572864/460033:ℝ)^n :=
    by rw [exp_nat_mul,exp_log (by norm_num)]
  have h₂ : exp (log (8*(N:ℝ))/n)=u^2 := by
    rw [show log (8*(N:ℝ))/n=log (8*(N:ℝ))/(2*n)+log (8*(N:ℝ))/(2*n) by ring,exp_add,pow_two]
  change (N:ℝ)≤21000000000000000000*(n:ℝ)*exp ((n:ℝ)*log (1572864/460033)+log (8*(N:ℝ))/n)*r
  rw [exp_add,h₁,h₂]
  calc
    _ ≤ _ := hdiv
    _ ≤ (1572864/460033:ℝ)^n*(21000000000000000000*(n:ℝ)*u^2)*r := by gcongr
    _ = _ := by ring

/-- A lower bound for every positive integer interval. All logarithms are
natural. The square-root exponent has coefficient strictly below the
one obtained from the 7/24 building block. -/
theorem optimized_three_bound (N : ℕ) (hN : 0<N) :
    (N:ℝ) ≤ 100000000000000000000*(1+sqrt (log (8*(N:ℝ))/log (1572864/460033)))*
      exp (2*sqrt (log (1572864/460033)*log (8*(N:ℝ))))*Set.IsAPOfLengthFree.maxCard 3 N := by
  let c := log (1572864/460033)
  let L := log (8*(N:ℝ))
  let t := sqrt (L/c)
  let n := ⌈t⌉₊
  have hc : 0<c := log_pos (by norm_num)
  have hL : 0<L := log_pos (by exact_mod_cast (show 1<8*N by omega))
  have ht : 0<t := sqrt_pos.2 (by positivity)
  have hn : 0<n := Nat.ceil_pos.mpr ht
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have htlo : t≤(n:ℝ) := Nat.le_ceil _
  have hthi : (n:ℝ)<t+1 := Nat.ceil_lt_add_one ht.le
  have hsq : t^2*c=L := (eq_div_iff (ne_of_gt hc)).mp (Real.sq_sqrt (by positivity))
  have hbalance : L/(n:ℝ)≤c*t := by
    apply (div_le_iff₀ hn').2
    nlinarith only [hsq,mul_le_mul_of_nonneg_left htlo (mul_pos hc ht).le]
  have hs : c*t=sqrt (c*L) := by
    have hss := Real.sq_sqrt (show 0≤c*L by positivity)
    have hnon := Real.sqrt_nonneg (c*L)
    have heq : (c*t)^2=(sqrt (c*L))^2 := by nlinarith only [hss,congrArg (·*c) hsq]
    nlinarith only [heq,hnon,mul_pos hc ht]
  have hex : (n:ℝ)*c+L/n≤c+2*sqrt (c*L) := by
    rw [← hs]
    nlinarith only [hbalance,mul_le_mul_of_nonneg_left hthi.le hc.le]
  have hE := exp_le_exp.mpr hex
  rw [exp_add c,show exp c=(1572864/460033:ℝ) by exact exp_log (by norm_num)] at hE
  have hcost := mul_le_mul hthi.le hE (exp_pos _).le (by linarith : 0≤t+1)
  have hmain := dimension_bound N n hN hn
  let r : ℝ := Set.IsAPOfLengthFree.maxCard 3 N
  change (N:ℝ)≤21000000000000000000*(n:ℝ)*exp ((n:ℝ)*c+L/n)*r at hmain
  change (N:ℝ)≤100000000000000000000*(1+t)*exp (2*sqrt (c*L))*r
  have hr : 0≤r := Nat.cast_nonneg _
  apply hmain.trans
  apply mul_le_mul_of_nonneg_right _ hr
  nlinarith only [hcost,mul_nonneg (show 0≤t+1 by linarith) (exp_pos (2*sqrt (c*L))).le]

theorem coefficient_comparison :
    2*sqrt (log (1572864/460033))<2*sqrt (log (24/7)) := by
  have h₁ : 0<log (1572864/460033) := log_pos (by norm_num)
  have h₂ : log (1572864/460033)<log (24/7) := Real.log_lt_log (by norm_num) (by norm_num)
  have hs := Real.sqrt_lt_sqrt h₁.le h₂
  linarith only [hs]

end LTS142.ThreeLayer
