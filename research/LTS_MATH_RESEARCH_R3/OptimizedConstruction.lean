import IntervalConstruction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

namespace LTS142.TwoArc
open Real

/-- Choose a radix in the permitted arithmetic progression at a uniformly
bounded multiplicative cost, for any positive integer dimension. -/
theorem rounded_radix (N n : ℕ) (hN : 0<N) (hn : 0<n) :
    ∃ b : ℕ, N≤(18*b+9)^n ∧
      18*(b:ℝ)+9≤28*exp (log (N:ℝ)/n) := by
  let u := exp (log (N:ℝ)/n)
  let b := ⌈u/18⌉₊
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hu : 1≤u := Real.one_le_exp (div_nonneg (log_nonneg (by exact_mod_cast hN)) hn'.le)
  have hlo : u/18 ≤ (b:ℝ) := Nat.le_ceil _
  have hhi : (b:ℝ)<u/18+1 := Nat.ceil_lt_add_one (by positivity)
  have hpow : u^n=(N:ℝ) := by
    dsimp [u]
    rw [← exp_nat_mul,show (n:ℝ)*(log (N:ℝ)/n)=log (N:ℝ) by field_simp,exp_log hN']
  refine ⟨b,?_,by linarith⟩
  have hwidth : u≤18*(b:ℝ)+9 := by linarith
  have := pow_le_pow_left₀ (by linarith : 0≤u) hwidth n
  rw [hpow] at this
  exact_mod_cast this

/-- A bound in every dimension. The leading exponential cost is split
between alphabet density and energy separation. -/
theorem dimension_bound (N n : ℕ) (hN : 0<N) (hn : 0<n) :
    (N:ℝ) ≤ 7056*(n:ℝ)*exp ((n:ℝ)*log (9/5)+2*log (N:ℝ)/n)*
      Set.IsAPOfLengthFree.maxCard 4 N := by
  obtain ⟨b,hpow,hb⟩ := rounded_radix N n hN hn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let n := d+1
  let u := exp (log (N:ℝ)/n)
  let r : ℝ := Set.IsAPOfLengthFree.maxCard 4 N
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hu : 1≤u := one_le_exp (div_nonneg (log_nonneg (by exact_mod_cast hN)) (by linarith))
  have hB : (18*(b:ℝ)+9)^2≤(28*u)^2 := pow_le_pow_left₀ (by positivity) hb 2
  have hu₂ : 1≤u^2 := by nlinarith only [hu,sq_nonneg (u-1)]
  have hnu : 1≤(n:ℝ)*u^2 := one_le_mul_of_one_le_of_one_le hn' hu₂
  have hbands : 8*(n:ℝ)*(18*(b:ℝ)+9)^2+1≤7056*(n:ℝ)*u^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hB (show 0≤8*(n:ℝ) by positivity),hnu]
  have hc : (N:ℝ)*5^n≤9^n*(8*(n:ℝ)*(18*(b:ℝ)+9)^2+1)*r := by
    dsimp only [r,n]
    exact_mod_cast radix_interval_bound N b d hpow
  have hdiv : (N:ℝ)≤(9/5:ℝ)^n*(8*(n:ℝ)*(18*(b:ℝ)+9)^2+1)*r := by
    rw [div_pow]
    apply (le_div_iff₀ (show 0<(5:ℝ)^n by positivity)).2 at hc
    calc
      _ ≤ _ := hc
      _ = _ := by ring
  have hr : 0≤r := Nat.cast_nonneg _
  have h₁ : exp ((n:ℝ)*log (9/5))=(9/5:ℝ)^n := by rw [exp_nat_mul,exp_log (by norm_num)]
  have h₂ : exp (2*log (N:ℝ)/n)=u^2 := by
    rw [show 2*log (N:ℝ)/n=log (N:ℝ)/n+log (N:ℝ)/n by ring,exp_add,pow_two]
  change (N:ℝ)≤7056*(n:ℝ)*exp ((n:ℝ)*log (9/5)+2*log (N:ℝ)/n)*r
  rw [exp_add,h₁,h₂]
  calc
    _ ≤ _ := hdiv
    _ ≤ (9/5:ℝ)^n*(7056*(n:ℝ)*u^2)*r := by gcongr
    _ = _ := by ring

/-- Explicit lower bound for four-term-free subsets of every interval of
length at least two. The leading loss is 2 sqrt(2 log(9/5) log N). -/
theorem optimized_four_bound (N : ℕ) (hN : 2≤N) :
    (N:ℝ) ≤ 13000*(1+sqrt (2*log (N:ℝ)/log (9/5)))*
      exp (2*sqrt (2*log (9/5)*log (N:ℝ)))*
      Set.IsAPOfLengthFree.maxCard 4 N := by
  let c := log (9/5)
  let L := log (N:ℝ)
  let t := sqrt (2*L/c)
  let n := ⌈t⌉₊
  have hc : 0<c := log_pos (by norm_num)
  have hL : 0<L := log_pos (by exact_mod_cast (show 1<N by omega))
  have ht : 0<t := sqrt_pos.2 (by positivity)
  have hn : 0<n := Nat.ceil_pos.mpr ht
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have htlo : t≤(n:ℝ) := Nat.le_ceil _
  have hthi : (n:ℝ)<t+1 := Nat.ceil_lt_add_one ht.le
  have hsq : t^2*c=2*L := (eq_div_iff (ne_of_gt hc)).mp (Real.sq_sqrt (by positivity))
  have hbalance : 2*L/(n:ℝ)≤c*t := by
    apply (div_le_iff₀ hn').2
    nlinarith only [hsq,mul_le_mul_of_nonneg_left htlo (mul_pos hc ht).le]
  have hs : c*t=sqrt (2*c*L) := by
    have hss := Real.sq_sqrt (show 0≤2*c*L by positivity)
    have hnon := Real.sqrt_nonneg (2*c*L)
    have heq : (c*t)^2=(sqrt (2*c*L))^2 := by nlinarith only [hss,congrArg (·*c) hsq]
    nlinarith only [heq,hnon,mul_pos hc ht]
  have hex : (n:ℝ)*c+2*L/n≤c+2*sqrt (2*c*L) := by
    rw [← hs]
    nlinarith only [hbalance,mul_le_mul_of_nonneg_left hthi.le hc.le]
  have hE := exp_le_exp.mpr hex
  rw [exp_add c,show exp c=(9/5:ℝ) by exact exp_log (by norm_num)] at hE
  have hcost := mul_le_mul hthi.le hE (exp_pos _).le (by linarith : 0≤t+1)
  have hmain := dimension_bound N n (by omega) hn
  let r : ℝ := Set.IsAPOfLengthFree.maxCard 4 N
  change (N:ℝ)≤7056*(n:ℝ)*exp ((n:ℝ)*c+2*L/n)*r at hmain
  change (N:ℝ)≤13000*(1+t)*exp (2*sqrt (2*c*L))*r
  have hr : 0≤r := Nat.cast_nonneg _
  apply hmain.trans
  apply mul_le_mul_of_nonneg_right _ hr
  nlinarith only [hcost,mul_nonneg (show 0≤t+1 by linarith) (exp_pos (2*sqrt (2*c*L))).le]

end LTS142.TwoArc
