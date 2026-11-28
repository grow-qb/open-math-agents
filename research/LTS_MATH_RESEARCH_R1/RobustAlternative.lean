import DeleteStability

namespace Erdos142Ambient
open Finset Erdos142Fourier Erdos142Window

theorem deletion_scales {N L α β t : ℝ} (hn : 0<N) (hL : 1≤L)
    (ha : 0<α) (hu : α≤1) (hd : N*(α-β)=t)
    (hsize : 4*10^13*L≤α^2*N) (ht : t≤α^2*N/(16*10^14*L)) :
    α≤2*β ∧ 10^13*L≤β^2*N := by
  have hα₂ : α^2≤α := by nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hu)]
  have hd₀ : α^2*N≤α*N := mul_le_mul_of_nonneg_right hα₂ hn.le
  have hm := (le_div_iff₀ (show 0<16*10^14*L by positivity)).mp ht
  have hhalf : α≤2*β := by
    by_contra! h
    have hdiff : 0<N*(α-β) := mul_pos hn (by linarith)
    have hbig := mul_le_mul_of_nonneg_right hL hdiff.le
    have hh := mul_lt_mul_of_pos_left h hn
    rw [← hd] at hm
    nlinarith only [hm,hd₀,hbig,hh,hdiff]
  refine ⟨hhalf,?_⟩
  have hβ : 0≤β := by linarith
  have hsq : α^2 ≤ (2*β)^2 := by gcongr
  have hh := mul_le_mul_of_nonneg_right hsq hn.le
  nlinarith only [hsize,hh]

theorem deletion_amplitude {N p L α β t a b : ℝ} (hn : 0<N) (hp : 2*N≤p)
    (hL : 0<L) (ha : 0≤α) (hβ : α≤2*β)
    (ht : t≤α^2*N/(16*10^14*L)) (hshift : b≤a+2*t/p) (hbig : β^2/(10^14*L)≤b) :
    α^2/(8*10^14*L)≤a := by
  have hp₀ : 0<p := by linarith
  have hs : α^2≤(2*β)^2 := by gcongr
  have hx := (le_div_iff₀ (show 0<16*10^14*L by positivity)).mp ht
  have hcost : 2*t/p ≤ α^2/(16*10^14*L) := by
    apply (div_le_div_iff₀ hp₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right hp (sq_nonneg α)
    nlinarith only [h,hx]
  have hba : β^2/(10^14*L)≤a+α^2/(16*10^14*L) := hbig.trans (hshift.trans (add_le_add (le_refl a) hcost))
  field_simp at hba ⊢
  nlinarith only [hba,hs]

/-- Any sufficiently small deletion that hits all the short triples
forces a minor-arc witness for the original, unmodified set. -/
theorem witness_of_small_cover {S T : Finset ℕ} {N D : ℕ}
    (hS : S⊆Icc 1 N) (hT : T⊆S) (hD : 2≤D)
    (hsz : 4*10^13*(loss D:ℝ)≤(density S N)^2*N)
    (hempty : shortPairs T (stride D) (10^9*D^9) N=∅)
    (ht : ((S\T).card:ℝ)≤(density S N)^2*N/(16*10^14*(loss D:ℝ))) :
    ∀ p (hp : p.Prime), 2*N<p → p<4*N →
      witness S N D p hp (density S N) ((density S N)^2/(8*10^14*(loss D:ℝ))) := by
  let α := density S N
  let β := density T N
  let L := loss D
  have hLn : 0<L := Nat.mul_pos (stride_pos D) (pow_pos (by omega : 0<D) 9)
  have hL : (1:ℝ)≤L := by exact_mod_cast hLn
  have hh : 0<α^2*N := (show 0<4*10^13*(L:ℝ) by positivity).trans_le hsz
  have hn : 0<N := by
    by_contra! h
    have he : N=0 := by omega
    rw [he,Nat.cast_zero,mul_zero] at hh
    exact hh.false
  have hα : 0<α := by
    rcases (density_facts hS hn).1.eq_or_lt with he|he
    · change 0=α at he; simp [← he] at hh
    · exact he
  have ⟨_,hd⟩ := density_delete hS hT hn
  have hn' : 0<(N:ℝ) := by exact_mod_cast hn
  have ⟨hβ,hs⟩ := deletion_scales hn' hL hα (density_facts hS hn).2.1 hd hsz ht
  have hβpos : 0<β := by change α≤2*β at hβ; linarith
  rcases quantitative_alternative T N D (hT.trans hS) hD hs with h|h
  · rw [hempty,card_empty,Nat.cast_zero] at h
    exact False.elim ((show 0<β^3*N^2/(10^12*(L:ℝ)) by positivity).not_ge h)
  intro p hp hNp hpN
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨j,hj,hlarge⟩ := h p hp hNp hpN
  refine ⟨j,hj,?_⟩
  let a := balancedCoeff (standardCharacter p) (liftSet p S) (interval p N) α j
  let b := balancedCoeff (standardCharacter p) (liftSet p T) (interval p N) β j
  have hdiff : ‖a-b‖≤2*((S\T).card:ℝ)/p := interval_delete_bound hS hT (by omega) hn j
  have htri : ‖b‖≤‖a‖+‖a-b‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le a (a-b)
  exact deletion_amplitude (p:=(p:ℝ)) hn' (by exact_mod_cast hNp.le) (by positivity : 0<(L:ℝ)) hα.le hβ ht
    (htri.trans (add_le_add (le_refl ‖a‖) hdiff)) hlarge

end Erdos142Ambient
