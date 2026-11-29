import ExtremalRadiusLaw

namespace LTS142.Rulers
open Filter Finset

noncomputable def invDensity (k N : ℕ) := N/Set.IsAPOfLengthFree.maxCard k N

noncomputable def densityBits (k N : ℕ) := Nat.log 2 (invDensity k N)

def coverBits (N : ℕ) := Nat.log 2 (Nat.log 2 (N+1)+1)

noncomputable def budgetBits (k N : ℕ) := densityBits k N+coverBits N+7

theorem extremal_range {N k : ℕ} (hn : 0<N) (hk : 2≤k) :
    0<Set.IsAPOfLengthFree.maxCard k N ∧ Set.IsAPOfLengthFree.maxCard k N≤N := by
  obtain ⟨K,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  obtain ⟨A,hA,_,he,hne⟩ := Erdos142Ambient.official_extremizer hn (show 0<K by omega)
  have h := card_le_card hA
  exact ⟨he ▸ card_pos.mpr hne,by simpa [← he] using h⟩

theorem budget_power {k N : ℕ} (hn : 0<N) (hk : 4≤k) :
    labelBudget k N≤2^(budgetBits k N) := by
  let r := Set.IsAPOfLengthFree.maxCard k N
  let D := invDensity k N
  let l := Nat.log 2 (N+1)+1
  obtain ⟨hr,hsize⟩ := extremal_range hn (show 2≤k by omega)
  have hD : 0<D := Nat.div_pos hsize hr
  have hN : N<(D+1)*r := (Nat.div_lt_iff_lt_mul hr).mp (by dsimp [D,invDensity,r]; omega)
  have hdiv : (2*N+1)/r<2*D+2 := (Nat.div_lt_iff_lt_mul hr).mpr (by nlinarith only [hN])
  have hmul := Nat.mul_le_mul_left (5*l) (show (2*N+1)/r+1≤4*D by omega)
  have hT : labelBudget k N≤20*l*D := by
    change 5*(l*((2*N+1)/r+1))≤_; nlinarith only [hmul]
  have hl := Nat.lt_pow_succ_log_self (by decide : 1<2) l
  have hh := Nat.lt_pow_succ_log_self (by decide : 1<2) D
  have hu := Nat.mul_le_mul (Nat.mul_le_mul (show 20≤2^5 by decide) hl.le) hh.le
  change 20*l*D≤2^5*2^(coverBits N+1)*2^(densityBits k N+1) at hu
  rw [← pow_add,← pow_add] at hu
  exact hT.trans (hu.trans (Nat.pow_le_pow_right (by decide) (by unfold budgetBits; omega)))

theorem dyadic_upper {k N : ℕ} (hn : 0<N) (hk : 4≤k) :
    Nat.log 2 (localRadius k N)≤2*budgetBits k N+138*(budgetBits k N).sqrt+1227 := by
  let T := labelBudget k N
  let B := budgetBits k N
  have hT : T≤2^B := budget_power hn hk
  have hL : Nat.log 2 T≤B := by
    simpa only [Nat.log_pow (by decide : 1<2)] using Nat.log_mono_right (b:=2) hT
  have hs := Nat.sqrt_le_sqrt hL
  have hS : squareOverhead T≤2^(138*B.sqrt+1227) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow := (all_length_radius_upper hn hk).trans (Nat.mul_le_mul (Nat.pow_le_pow_left hT 2) hS)
  rw [← pow_mul,← pow_add] at hpow
  have hh := Nat.log_mono_right (b:=2) hpow
  rw [Nat.log_pow (by decide : 1<2)] at hh
  change Nat.log 2 (localRadius k N)≤2*B+138*B.sqrt+1227
  rw [show 2*B+138*B.sqrt+1227=B*2+(138*B.sqrt+1227) by ring]
  exact hh

theorem dyadic_lower {k : ℕ} (hk : 4≤k) : ∀ᶠ N : ℕ in atTop,
    2*densityBits k N≤Nat.log 2 (localRadius k N)+6 := by
  filter_upwards [all_length_radius_lower hk,eventually_ge_atTop (1:ℕ)] with N h hn
  let r := Set.IsAPOfLengthFree.maxCard k N
  let D := invDensity k N
  let R := localRadius k N
  obtain ⟨hr,hsize⟩ := extremal_range (N:=N) (k:=k) (by omega) (by omega)
  have hD : 0<D := Nat.div_pos hsize hr
  have hN : D*r≤N := Nat.div_mul_le_self ..
  have hsq := (Nat.pow_le_pow_left hN 2).trans h
  have hDR : D^2≤36*R := Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_pow] using hsq) (Nat.pow_pos hr)
  have hlog : 2^(densityBits k N)≤D := Nat.pow_log_le_self 2 hD.ne'
  have hu := Nat.lt_pow_succ_log_self (by decide : 1<2) R
  have hv : 36*R<2^6*2^(Nat.log 2 R+1) := lt_of_le_of_lt (Nat.mul_le_mul_right R (by decide : 36≤2^6))
    (Nat.mul_lt_mul_of_pos_left hu (by decide))
  have hfinal := ((Nat.pow_le_pow_left hlog 2).trans hDR).trans_lt hv
  rw [← pow_mul,← pow_add] at hfinal
  have he : densityBits k N*2<6+(Nat.log 2 R+1) := by
    by_contra! hbad; exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) hbad)) hfinal
  change 2*densityBits k N≤Nat.log 2 R+6
  omega

end LTS142.Rulers
