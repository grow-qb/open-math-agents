import DyadicRadius
import OptimizedConstruction

namespace LTS142.Rulers
open Filter Topology

/-- An explicit dyadic form of the external super-polylogarithmic density
estimate. No density theorem enters the finite radius comparisons. -/
def SparseRelativeToLog (k : ℕ) : Prop :=
  ∀ m : ℕ, ∀ᶠ N : ℕ in atTop, m*(coverBits N+1)≤densityBits k N

theorem sparsity_from_polylogs {k : ℕ} (hk : 4≤k)
    (h : ∀ m : ℕ, ∀ᶠ N : ℕ in atTop,
      (Nat.log 2 (N+1)+1)^m*Set.IsAPOfLengthFree.maxCard k N≤N) :
    SparseRelativeToLog k := by
  intro m
  filter_upwards [h (2*m),eventually_ge_atTop (1:ℕ)] with N hh hn
  let H := coverBits N
  let l := Nat.log 2 (N+1)+1
  obtain ⟨hr,_⟩ := extremal_range (N:=N) (k:=k) (by omega) (by omega)
  have hD : l^(2*m)≤ invDensity k N := (Nat.le_div_iff_mul_le hr).mpr hh
  have hp : 2^H≤l := Nat.pow_log_le_self _ (by dsimp [l]; omega)
  have hz := (Nat.pow_le_pow_left hp (2*m)).trans hD
  rw [← pow_mul] at hz
  have hL := Nat.log_mono_right (b:=2) hz
  rw [Nat.log_pow (by decide : 1<2)] at hL
  have hnlog : 1≤Nat.log 2 (N+1) := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  have hHl : 1≤H := (Nat.le_log_iff_pow_le (by decide) (by dsimp [l]; omega : l≠0)).mpr (by dsimp [l]; omega)
  have hm := Nat.mul_le_mul_left m hHl
  change m*(H+1)≤Nat.log 2 (invDensity k N)
  nlinarith only [hL,hm]

theorem dyadic_squeeze {k : ℕ} (hk : 4≤k) (hs : SparseRelativeToLog k) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      m*Nat.log 2 (localRadius k N)≤(2*m+1)*densityBits k N ∧
      2*m*densityBits k N≤m*Nat.log 2 (localRadius k N)+densityBits k N := by
  filter_upwards [hs (5000*(m+1)),hs ((552*(m+1))^2),dyadic_lower hk,
    eventually_ge_atTop (1:ℕ)] with N hbase hroot hlo hn
  let H := coverBits N
  let L := densityBits k N
  let B := budgetBits k N
  let s := B.sqrt
  let d := Nat.log 2 (localRadius k N)
  have hu := dyadic_upper (N:=N) (by omega) hk
  change d≤2*B+138*s+1227 at hu
  change 2*L≤d+6 at hlo
  change 5000*(m+1)*(H+1)≤L at hbase
  change (552*(m+1))^2*(H+1)≤L at hroot
  have hroot' : (552*(m+1))^2≤B := by
    have hh := Nat.mul_le_mul_left ((552*(m+1))^2) (show 1≤H+1 by omega)
    change (552*(m+1))^2≤L+H+7
    omega
  have hlarge : 552*(m+1)≤s := Nat.le_sqrt'.mpr hroot'
  have hsq : s*s≤B := Nat.sqrt_le _
  have hB : B=L+H+7 := rfl
  have hshelp := Nat.mul_le_mul_right s hlarge
  have hup := Nat.mul_le_mul_left m hu
  have hdown := Nat.mul_le_mul_left m hlo
  change m*d≤(2*m+1)*L ∧ 2*m*L≤m*d+L
  have hcost : 552*m*s≤2*L := by
    rw [hB] at hsq
    nlinarith only [hbase,hshelp,hsq,Nat.zero_le (m*H),Nat.zero_le s,Nat.zero_le m]
  rw [hB] at hup
  constructor <;> nlinarith only [hup,hdown,hcost,hbase,Nat.zero_le (m*H),Nat.zero_le m,Nat.zero_le H]

/-- Exact limiting square exponent of the midpoint radius in terms
of the actual extremal density, conditional only on the stated rate. -/
theorem log_radius_limit {k : ℕ} (hk : 4≤k) (hs : SparseRelativeToLog k) :
    Tendsto (fun N : ℕ => (Nat.log 2 (localRadius k N):ℝ)/(densityBits k N:ℝ)) atTop (𝓝 2) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  have hm' : (0:ℝ)<m := (one_div_pos.mpr hε).trans hm
  have hscale : 1<(m:ℝ)*ε := (div_lt_iff₀ hε).mp hm
  filter_upwards [dyadic_squeeze hk hs m,hs 1] with N hp hsize
  let L := densityBits k N
  let d := Nat.log 2 (localRadius k N)
  have hL : 0<L := by dsimp [L]; omega
  have hL' : (0:ℝ)<L := by exact_mod_cast hL
  have hup : (m:ℝ)*d≤(2*m+1)*(L:ℝ) := by exact_mod_cast hp.1
  have hlow : 2*(m:ℝ)*L≤m*(d:ℝ)+L := by exact_mod_cast hp.2
  have heL := mul_lt_mul_of_pos_right hscale hL'
  have hl : (2-ε)*(L:ℝ)<d := lt_of_mul_lt_mul_left (a:=(m:ℝ)) (by nlinarith only [hlow,heL]) hm'.le
  have hu : (d:ℝ)<(2+ε)*L := lt_of_mul_lt_mul_left (a:=(m:ℝ)) (by nlinarith only [hup,heL]) hm'.le
  have hdl := (lt_div_iff₀ hL').mpr hl
  have hdu := (div_lt_iff₀ hL').mpr hu
  change dist ((d:ℝ)/L) 2<ε
  rw [Real.dist_eq,abs_lt]; constructor <;> linarith

end LTS142.Rulers
