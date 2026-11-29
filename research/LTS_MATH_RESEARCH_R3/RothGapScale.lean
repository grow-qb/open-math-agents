import QuantitativeGap
import ThreeLayerInterval

namespace LTS142.Gap
open Finset Filter
open LTS142.Rulers

noncomputable def inverseRoth (X : ℕ) := X / extrem 3 (2*X)

noncomputable def gapBits (X : ℕ) := Nat.log 2 (inverseRoth X) / 1024

/-- An elementary dyadic Behrend bound, used only to compare the two scales
in the additive separation estimate. -/
theorem coarse_roth_lower {X : ℕ} (hx : 0<X) :
    X≤2^(128*depth X)*extrem 3 (2*X) := by
  let t := depth X
  let b := 2^t
  have ht : 0<t := by dsimp [t,depth]; omega
  have hs : t-1+1=t := by omega
  have hp : X≤2^(t^2) := (depth_covers X).le
  have width : 2^(t+3)≤6144*(b+1) := by rw [pow_add]; dsimp [b]; omega
  have fits : 8*X≤(6144*(b+1))^((t-1+1)+(t-1+1)) := by
    rw [hs]
    have hh := Nat.mul_le_mul_left 8 hp
    rw [show (8:ℕ)=2^3 by decide,←pow_add] at hh
    refine hh.trans ((Nat.pow_le_pow_right (j:=(t+3)*(t+t)) (by decide) ?_).trans ?_)
    · show 3+t^2≤(t+3)*(t+t)
      nlinarith only [ht,Nat.zero_le (t*t)]
    · rw [pow_mul]; exact Nat.pow_le_pow_left width _
  have raw := LTS142.ThreeLayer.radix_interval_bound X b (t-1) fits
  rw [hs] at raw
  have hpB : 6144*(b+1)≤2^(t+14) := by
    rw [pow_add]; change 6144*(b+1)≤b*16384
    have hb : 0<b := by dsimp [b]; positivity
    omega
  have hn : t≤2^t := Nat.le_of_lt (Nat.lt_two_pow_self (n:=t))
  have bulk := Nat.mul_le_mul (Nat.mul_le_mul (show 120795955328≤(2:ℕ)^37 by decide) hn)
    (Nat.pow_le_pow_left hpB 2)
  rw [←pow_add,←pow_mul,←pow_add,show 37+t+(t+14)*2=3*t+65 by omega] at bulk
  have hb1 : 120795955328*t*(6144*(b+1))^2+1≤2^(3*t+66) := by
    rw [show 3*t+66=3*t+65+1 by omega,pow_succ (2:ℕ) (3*t+65)]
    have hb2 : 0<2^(3*t+65) := by positivity
    omega
  have hnum := Nat.pow_le_pow_left (show (1572864:ℕ)≤2^21 by decide) t
  rw [←pow_mul] at hnum
  have cost := Nat.mul_le_mul hnum hb1
  rw [←pow_add] at cost
  have cost' := cost.trans (Nat.pow_le_pow_right (n:=2) (by decide) (show 21*t+(3*t+66)≤128*t by omega))
  have grow : extrem 3 X≤extrem 3 (2*X) := by
    simp only [extrem,Erdos142Ambient.official_r3_eq]; exact rothNumberNat.monotone (by omega)
  have first : X≤X*460033^t := Nat.le_mul_of_pos_right _ (by positivity)
  exact (first.trans raw).trans (Nat.mul_le_mul cost' grow)

/-- The true inverse Roth density grows without bound. -/
theorem inverse_roth_large (K : ℕ) : ∀ᶠ X : ℕ in atTop, K ≤ inverseRoth X := by
  let ε : ℝ := 1/(2*((K:ℝ)+1))
  have he : 0<ε := by dsimp [ε]; positivity
  have small := (Asymptotics.isLittleO_iff.mp rothNumberNat_isLittleO_id) he
  obtain ⟨H,hH⟩ := eventually_atTop.mp small
  filter_upwards [eventually_ge_atTop H,eventually_ge_atTop 1] with X hx hx'
  have h := hH (2*X) (by omega)
  simp only [Real.norm_natCast,Nat.cast_mul,Nat.cast_ofNat] at h
  have hr : 0<extrem 3 (2*X) := (extremal_range (by omega) (by decide : 2≤3)).1
  dsimp [inverseRoth]
  apply (Nat.le_div_iff_mul_le hr).mpr
  rw [extrem,Erdos142Ambient.official_r3_eq]
  rw [Real.norm_of_nonneg (by positivity : (0:ℝ)≤2*(X:ℝ))] at h
  change (rothNumberNat (2*X):ℝ)≤1/(2*((K:ℝ)+1))*(2*(X:ℝ)) at h
  have h' : (rothNumberNat (2*X):ℝ)≤(X:ℝ)/((K:ℝ)+1) := by
    convert h using 1; field_simp
  have hh := (le_div_iff₀ (by positivity)).mp h'
  have hn : (0:ℝ)≤rothNumberNat (2*X) := by positivity
  exact_mod_cast (show (K:ℝ)*rothNumberNat (2*X)≤X by nlinarith only [hh,hn])

/-- Both the gap threshold and the proportion of exceptions depend only on
the actual inverse Roth density of the window. There is no restriction on its origin. -/
theorem adaptive_gap {X : ℕ} (hx : 0<X) (hs : 16≤gapBits X) (a : ℕ) :
    2^(gapBits X)*(badWindow (2^(gapBits X)^2) a X).card≤X := by
  let R := extrem 3 (2*X)
  have hr : 0<R := (extremal_range (by omega) (by decide : 2≤3)).1
  let U := inverseRoth X
  let l := Nat.log 2 U
  let s := gapBits X
  have split : 1024*s≤l := by dsimp [s,gapBits,l,U]; omega
  have hu : 0<U := by
    by_contra! he; have h0 : U=0 := by omega
    change 16≤l/1024 at hs; simp [l,h0] at hs
  have hh : 2^l≤U := Nat.pow_log_le_self _ hu.ne'
  have bound := coarse_roth_lower hx
  have hU : U≤2^(128*depth X) := by
    have m : U*R≤X := Nat.div_mul_le_self _ _
    exact Nat.le_of_mul_le_mul_right (m.trans bound) hr
  have hl : l≤128*depth X := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hh.trans hU)
  have ds : 2*s≤(Nat.log 2 X).sqrt := by change l≤128*((Nat.log 2 X).sqrt+1) at hl; omega
  apply exponential_gap hs
  · have hsq := (Nat.pow_le_pow_left ds 2).trans (Nat.sqrt_le' _)
    exact (Nat.pow_le_pow_right (by decide) (by nlinarith only [hsq] : 4*s^2≤Nat.log 2 X)).trans
      (Nat.pow_log_le_self 2 hx.ne')
  · apply (Nat.le_div_iff_mul_le hr).mp
    exact (Nat.pow_le_pow_right (by decide) (show 17*s≤l by omega)).trans hh

theorem gap_bits_large (K : ℕ) : ∀ᶠ X : ℕ in atTop, K≤gapBits X := by
  filter_upwards [inverse_roth_large (2^(1024*K))] with X h
  have hpos : 0<2^(1024*K) := by positivity
  have hu : inverseRoth X≠0 := (hpos.trans_le h).ne'
  have hl := (Nat.le_log_iff_pow_le (by decide : 1<2) hu).mpr h
  unfold gapBits; omega

/-- For every fixed power of the true inverse Roth density, the gap exceeds
that power outside a set of lengths of uniformly vanishing proportion. -/
theorem inverse_power_gap (m J : ℕ) : ∀ᶠ X : ℕ in atTop, ∀ a : ℕ,
    J*(badWindow ((inverseRoth X)^m) a X).card≤X := by
  filter_upwards [gap_bits_large (16+J+2048*m),eventually_ge_atTop 1] with X hs hx
  intro a
  let s := gapBits X
  let l := Nat.log 2 (inverseRoth X)
  have hl : l+1≤1024*(s+1) := by dsimp [s,gapBits,l]; omega
  have hscale : (l+1)*m≤s^2 := by
    have hm := Nat.mul_le_mul_right m hl
    have hm' := Nat.mul_le_mul_right s (show 2048*m≤s by omega)
    have hm'' := Nat.mul_le_mul_right (1024*m) (show 1≤s by omega)
    nlinarith only [hm,hm',hm'']
  have upper := Nat.lt_pow_succ_log_self (by decide : 1<2) (inverseRoth X)
  have cost := Nat.pow_le_pow_left upper.le m
  rw [←pow_mul] at cost
  have go := cost.trans (Nat.pow_le_pow_right (n:=2) (by decide) hscale)
  have subset : badWindow ((inverseRoth X)^m) a X⊆badWindow (2^s^2) a X := by
    intro i hi; obtain ⟨hr,ht⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hr,by omega⟩
  have mul := Nat.mul_le_mul (show J≤2^s by have := Nat.lt_two_pow_self (n:=s); omega) (card_le_card subset)
  exact mul.trans (adaptive_gap (by omega) (by omega) a)

end LTS142.Gap
