import SmoothScales
import RadiusLimit

namespace LTS142.Rulers
open Filter Topology

/-- A quantifier-explicit finite-net upper estimate at arbitrary large N. -/
theorem three_radius_squeeze (H : ℕ) (hH : 0<H) :
    ∀ᶠ N : ℕ in atTop, 6*H*localRadius 3 N≤(2*H+3)*N := by
  obtain ⟨K,C,hnet⟩ := smooth_net hH
  filter_upwards [eventually_ge_atTop (3*K),eventually_ge_atTop (3*(H+1)+3*H*(7^C+3))] with N hn hlarge
  let n := 2*N/3+1
  obtain ⟨k,m,hm,hlo,hhi⟩ := hnet n (by dsimp [n]; omega)
  let D := mixedDigits m k
  obtain ⟨he,hsk⟩ := mixed_dimensions m k
  change 2*D.width+1=7^m*3^k at he
  change 2*D.skew+1=7^m at hsk
  rw [Nat.mul_comm (7^m)] at he
  have hm' := Nat.pow_le_pow_right (n:=7) (by decide) hm
  have hN : N≤3*D.width+4 := by dsimp [n] at hlo; omega
  have hw := (radius_shorten (k:=3) hN).trans (least_radius (three_radius_witness D))
  have hu : 2*localRadius 3 N≤3^k*7^m+7^C+2 := by omega
  have hu' := Nat.mul_le_mul_left (3*H) hu
  have hhi' := Nat.mul_le_mul_left 3 hhi
  have hn' : 3*n≤2*N+3 := by dsimp [n]; omega
  have hmul := Nat.mul_le_mul_left (H+1) hn'
  nlinarith only [hu',hhi',hmul,hlarge,Nat.zero_le H]

/-- Sharp leading radius for three-free restricted midpoint bases. -/
theorem three_radius_limit :
    Tendsto (fun N : ℕ => (localRadius 3 N:ℝ)/(N:ℝ)) atTop (𝓝 (1/3:ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨H,hH⟩ := exists_nat_gt (1/ε)
  have hp : (0:ℝ)<H := (one_div_pos.mpr hε).trans hH
  have hp' : 0<H := by exact_mod_cast hp
  have hscale := (div_lt_iff₀ hε).mp hH
  filter_upwards [three_radius_squeeze H hp',eventually_ge_atTop (1:ℕ)] with N hupper hN
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let R : ℝ := localRadius 3 N
  have hu : 6*(H:ℝ)*R≤(2*(H:ℝ)+3)*N := by dsimp [R]; exact_mod_cast hupper
  have hl : (N:ℝ)+2≤3*R := by dsimp [R]; exact_mod_cast three_radius_lower N
  have hprod := mul_lt_mul_of_pos_right hscale hn
  have hright : R<(1/3+ε)*(N:ℝ) := by
    apply lt_of_mul_lt_mul_left (a:=(H:ℝ)) _ hp.le
    nlinarith only [hu,hprod,hn]
  change |R/(N:ℝ)-1/3|<ε
  rw [abs_lt]
  constructor
  · have hleft : (1/3-ε)*(N:ℝ)<R := by nlinarith only [hl,mul_pos hε hn]
    have h := (lt_div_iff₀ hn).mpr hleft; linarith
  · have h := (div_lt_iff₀ hn).mpr hright; linarith

end LTS142.Rulers
