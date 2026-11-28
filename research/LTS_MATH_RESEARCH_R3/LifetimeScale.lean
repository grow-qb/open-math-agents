import PlantedLifetime

namespace LTS142.Rulers
open Finset Filter

theorem radius_pos (N : ℕ) : 0<radius N := by unfold radius; positivity

theorem radius_subpower (t : ℕ) : ∀ᶠ N : ℕ in atTop, radius N^t≤N := by
  apply eventually_atTop.mpr
  let K := 200*(t+1)
  refine ⟨2^(K^2),?_⟩
  intro N hN
  have hpos : 0<N := (Nat.two_pow_pos _).trans_le hN
  let s := (Nat.log 2 N).sqrt
  have hlog := (Nat.le_log_iff_pow_le (by decide : 1<2) hpos.ne').mpr hN
  have hK : K≤s := Nat.le_sqrt'.mpr hlog
  have hsq : s*s≤Nat.log 2 N := Nat.sqrt_le _
  have hunit : 1≤s := by dsimp [K] at hK; omega
  have hsmall : 13*(4*(s+1)+7)*t≤s*s := by
    have h₁ := Nat.mul_le_mul_left s hK
    have h₂ := Nat.mul_le_mul_right t hunit
    dsimp only [K] at h₁
    nlinarith only [h₁,h₂,Nat.zero_le s,Nat.zero_le (s*t)]
  calc
    _ ≤ (((2:ℕ)^13)^(4*(s+1)+7))^t :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide) _) _
    _ = 2^(13*(4*(s+1)+7)*t) := by rw [← pow_mul,← pow_mul,mul_assoc]
    _ ≤ 2^(Nat.log 2 N) := Nat.pow_le_pow_right (by decide) (hsmall.trans hsq)
    _ ≤ N := Nat.pow_log_le_self 2 hpos.ne'

theorem block_rounding {N B q : ℕ} (hB : 0<B) (hn : 64*B*(q+1)≤N) :
    ∃ m : ℕ, 0<m ∧ (2*q+2)*(8*(B*m)+1)≤N ∧ N≤64*B*(q+1)*m := by
  let D := 32*B*(q+1)
  have hd : 0<D := by dsimp [D]; positivity
  have h₂ : 2*D≤N := by dsimp only [D]; nlinarith only [hn]
  let m := N/D
  have hm : 0<m := Nat.div_pos (by omega) hd
  have he := Nat.div_add_mod N D
  have hr := Nat.mod_lt N hd
  change D*m+N%D=N at he
  have hd' := Nat.mul_le_mul_left D hm
  have hb' : 1≤B*m := Nat.mul_pos hB hm
  have hmid := Nat.mul_le_mul_left (q+1) hb'
  refine ⟨m,hm,?_,?_⟩
  · dsimp only [D] at he
    nlinarith only [he,hmid,Nat.zero_le (N%(32*B*(q+1))),Nat.zero_le (B*m),Nat.zero_le (q*(B*m))]
  · dsimp only [D] at he hr hd'
    nlinarith only [he,hr,hd']

theorem average_from_total {N B q m : ℕ} (hN : 0<N) (hm : 0<m) (V : Finset ℕ)
    (hc : V.card≤4*N) (hscale : N≤64*B*(q+1)*m)
    (hs : ((q:ℝ)+1)*(m:ℝ)^3≤∑ x∈V, lifetime V x) :
    (N:ℝ)^2≤1048576*(B:ℝ)^3*((q:ℝ)+1)^2*meanLifetime V := by
  have hnon := sum_nonneg (s:=V) fun x hx => (lifetime_admissible V).1 x hx
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hpos : (0:ℝ)<∑ x∈V, lifetime V x := lt_of_lt_of_le (by positivity) hs
  have hV : 0<V.card := by
    by_contra! hh
    have he : V=∅ := card_eq_zero.mp (by omega)
    simp [he] at hpos
  have hVc : (0:ℝ)<V.card := by exact_mod_cast hV
  have hmean : 0≤meanLifetime V := div_nonneg hnon hVc.le
  have hvsum : meanLifetime V*(V.card:ℝ)=∑ x∈V, lifetime V x := div_mul_cancel₀ _ hVc.ne'
  have hsize : (V.card:ℝ)≤4*N := by exact_mod_cast hc
  have hsm : (N:ℝ)≤64*(B:ℝ)*((q:ℝ)+1)*m := by exact_mod_cast hscale
  have hcub := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) N) hsm 3
  have hUK := mul_le_mul_of_nonneg_right hs (show 0≤(64*(B:ℝ))^3*((q:ℝ)+1)^2 by positivity)
  have hvol := mul_le_mul_of_nonneg_left hsize hmean
  rw [hvsum] at hvol
  have hvol' := mul_le_mul_of_nonneg_right hvol (show 0≤(64*(B:ℝ))^3*((q:ℝ)+1)^2 by positivity)
  apply le_of_mul_le_mul_left (a:=(N:ℝ)) _ (by exact_mod_cast hN)
  nlinarith only [hcub,hUK,hvol']

theorem half_max_mean {N : ℕ} (hN : 0<N) :
    ∃ Z⊆Icc 1 (4*N), (Z:Set ℕ).IsAPOfLengthFree (4:ℕ) ∧
      Set.IsAPOfLengthFree.maxCard 4 (4*N)≤2*Z.card ∧
      ∀ q : ℕ, 64*radius N*(q+1)≤N → ∀ F : Finset ℕ, F.card≤q →
        (N:ℝ)^2≤1048576*(radius N:ℝ)^3*((q:ℝ)+1)^2*meanLifetime (Z \ F) := by
  obtain ⟨Z,hZ,hf,hm,ht⟩ := half_max_robust_lifetime hN
  refine ⟨Z,hZ,hf,hm,?_⟩
  intro q hq F hF
  obtain ⟨m,hpos,hroom,hs⟩ := block_rounding (radius_pos N) hq
  have hcard : (Z \ F).card≤4*N := by
    have hh := card_le_card ((sdiff_subset : Z \ F⊆Z).trans hZ)
    simpa using hh
  exact average_from_total hN hpos _ hcard hs (ht m q hpos hroom F hF)

end LTS142.Rulers
