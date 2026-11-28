import DensityFree
import GradientComb
import StepBarrier
import ExtremalSpectrum

namespace Erdos142Ambient
open Finset Erdos142Window Erdos142Fourier Erdos142Arcs Erdos142Direct

/-- The sparse Fourier estimate holds up to and including the last
permitted positive difference, even when it is the only one. -/
theorem endpoint_starts {S : Finset ℕ} {N D p d : ℕ} (hS : S⊆Icc 1 N)
    (hD : 2≤D) (hp : p.Prime) (hNp : 2*N<p) (hbase : 10^9*loss D≤N)
    (hq : stride D∣d) (hstep : (10^9*D^9)*d≤N) {s : ℝ} (hs : 0≤s)
    (he : (p:ℝ)^2*s^2≤S.card/1000) (hnw : ¬witness S N D p hp (density S N) s) :
    9*(S.card:ℝ)/10≤((starts S d).card:ℝ) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let χ := standardCharacter p
  let A := liftSet p S
  let I := interval p N
  let α := density S N
  let f := fun x => ind A x-α*ind I x
  let U := modes (p:=p) D (N/D^4)
  let c := balancedCoeff χ A I α
  have hQ := stride_pos D
  have hD₄ : 0<D^4 := by positivity
  have hD₉ : 0<D^9 := by positivity
  have h49 : D^4≤D^9 := Nat.pow_le_pow_right (by omega) (by decide)
  have hL : D^9≤loss D := Nat.le_mul_of_pos_left _ hQ
  have hb : 10^9*D^9≤N := (Nat.mul_le_mul_left _ hL).trans hbase
  have hn : 0<N := by omega
  have ⟨hm,hfloor,_⟩ := floor_window hD₄ (show D^4≤N by omega)
  have ⟨ha,hu,hd⟩ := density_facts hS hn
  have hAc : A.card=S.card := card_lift S fun x hx => (mem_Icc.mp (hS hx)).2.trans_lt (by omega)
  have hIc : I.card=N := card_interval (by omega)
  have hAI : A⊆I := fun _ hx => (mem_lift ..).mpr (hS ((mem_lift ..).mp hx))
  let δ := (S.card:ℝ)/p
  have hp' : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hmean : (p:ℝ)*δ=S.card := by dsimp [δ]; field_simp
  have hcoef := (coeff_bounds χ A I hAI α δ ha hu (by rwa [hIc,hAc]) (by rwa [hAc])
    (by rw [hIc]; exact_mod_cast hNp.le)).2.1
  have hhigh (j) : ‖high U c j‖≤s := by
    by_cases hj : j∈U
    · simpa [high,hj] using hs
    · simp only [high,if_neg hj]
      exact le_of_lt (lt_of_not_ge fun hh => hnw ⟨j,hj,hh⟩)
  have hhi := sum_le_sum (s:=univ) (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hhigh j) 2)
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hhi
  have hhi' := mul_le_mul_of_nonneg_left hhi hp'.le
  have hlow := mul_le_mul_of_nonneg_left hcoef hp'.le
  rw [hmean] at hlow
  have hdm : (10^9*d)*D^4≤2*D^4*(N/D^4) := by
    have hh := Nat.mul_le_mul_left (10^9*d) h49
    calc _ ≤ (10^9*d)*D^9 := hh
         _ ≤ N := by simpa [mul_assoc,mul_left_comm,mul_comm] using hstep
         _ ≤ _ := hfloor
  have hdm' : 10^9*d≤2*(N/D^4) := Nat.le_of_mul_le_mul_right (by simpa [mul_assoc,mul_left_comm,mul_comm] using hdm) hD₄
  have hdN : 10^9*d≤N := (Nat.mul_le_mul_right d (Nat.le_mul_of_pos_right _ hD₉)).trans hstep
  have hgrad (t : ℕ) (ht : t≤2*d) (hdvd : stride D∣t) :
      (∑ x, (ind A x-ind A (x+t))^2) ≤ 9*((p:ℝ)*δ)/1000 := by
    have hU (j) (hj : j∈U) : ‖χ.val ((t:ZMod p)*j)-1‖≤1/100 := by
      apply (major_generator χ hm (fun _ h₁ h₂ => (dvd_stride h₁ h₂).trans hdvd)
        (generator_bound (by omega)) hj).trans
      have htm : 800*t≤N/D^4 := by omega
      apply (div_le_div_iff₀ (by exact_mod_cast hm) (by norm_num)).mpr
      exact_mod_cast (by omega : 8*t*100≤1*(N/D^4))
    have hupp := gradient_upper_at χ f (t:ZMod p) U (1/100) hU
    change (∑ x,(f (x+t)-f x)^2)≤(p:ℝ)*((1/100:ℝ)^2*(∑ j,‖c j‖^2)+4*∑ j,‖high U c j‖^2) at hupp
    have hpt (x : ZMod p) : (ind A x-ind A (x+t))^2 ≤
        2*(f (x+t)-f x)^2+2*α^2*(ind I (x+t)-ind I x)^2 := by
      dsimp only [f]
      nlinarith only [sq_nonneg (ind A (x+t)-ind A x-2*α*(ind I (x+t)-ind I x))]
    have hsum := sum_le_sum (s:=univ) fun x _ => hpt x
    simp only [sum_add_distrib,← mul_sum] at hsum
    have hbound := interval_shift_energy (p:=p) (N:=N) (q:=t) hp.one_lt (by omega)
    have hb' := mul_le_mul_of_nonneg_left hbound (show 0≤2*α^2 by positivity)
    have htN : 100000*(t:ℝ)≤N := by exact_mod_cast (show 100000*t≤N by omega)
    have ht' := mul_le_mul_of_nonneg_right htN (sq_nonneg α)
    have hα₂ : α^2≤α := by nlinarith only [mul_nonneg ha (sub_nonneg.mpr hu)]
    have hNα := mul_le_mul_of_nonneg_left hα₂ (Nat.cast_nonneg (α:=ℝ) N)
    change (N:ℝ)*α=S.card at hd
    change 2*α^2*(∑ x, (ind I (x+t)-ind I x)^2)≤_ at hb'
    change p*(∑ j, ‖c j‖^2)≤(S.card:ℝ) at hlow
    rw [hmean]
    nlinarith only [hsum,hb',hupp,hhi',he,hlow,ht',hNα,hd,Nat.cast_nonneg (α:=ℝ) S.card]
  have hh := triple_of_defect A (d:ZMod p) δ (by rw [hAc,hmean]) (by
    intro t ht
    rcases mem_insert.mp ht with h|h
    · subst t; exact hgrad d (by omega) hq
    · rw [mem_singleton] at h; subst t
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using hgrad (2*d) le_rfl (dvd_mul_of_dvd_right hq 2))
  rw [hAc] at hh
  exact hh.trans_eq (lift_starts_sum hS hNp (by omega))

theorem endpoint_count {S : Finset ℕ} {N D : ℕ} (hS : S⊆Icc 1 N)
    (hD : 2≤D) (hbase : 10^9*loss D≤N)
    (hrich : ∀ e : ℕ, e≤N/(10^9*loss D) →
      9*(S.card:ℝ)/10≤((starts S (stride D*e)).card:ℝ)) :
    density S N*N^2/(10^10*(loss D:ℝ)) ≤ ((shortPairs S (stride D) (10^9*D^9) N).card:ℝ) := by
  let L := loss D
  let Q := stride D
  let m := N/(10^9*L)
  have hL : 0<L := Nat.mul_pos (stride_pos D) (pow_pos (by omega : 0<D) 9)
  have hn : 0<N := by change 10^9*L≤N at hbase; omega
  have hwin : N≤2*10^9*L*m := by
    obtain ⟨_,h,_⟩ := Erdos142Arcs.floor_window (N:=N) (by positivity : 0<10^9*L)
      (by change 10^9*L≤N at hbase; omega)
    simpa only [mul_assoc] using h
  have hsum := sum_le_sum (s:=range m) fun e he =>
    hrich (e+1) (by change e+1≤m; have := mem_range.mp he; omega)
  simp only [sum_const,card_range,nsmul_eq_mul] at hsum
  have hf := shortPairs_card S (stride_pos D) (show 0<10^9*D^9 by positivity) N
  have he : (10^9*D^9)*stride D=10^9*L := by dsimp [L,loss]; ring
  rw [he] at hf
  have hr : ((shortPairs S Q (10^9*D^9) N).card:ℝ)=2*∑ e ∈ range m, ((starts S (Q*(e+1))).card:ℝ) := by exact_mod_cast hf
  have hd := (density_facts hS hn).2.2
  have hh : (m:ℝ)*(S.card:ℝ) ≤ 2*((shortPairs S Q (10^9*D^9) N).card:ℝ) := by
    nlinarith only [hsum,hr,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_nonneg (α:=ℝ) S.card)]
  have hWr : (N:ℝ) ≤ 2*10^9*(L:ℝ)*m := by exact_mod_cast hwin
  have hz := mul_le_mul_of_nonneg_right hWr (Nat.cast_nonneg (α:=ℝ) S.card)
  have hz' := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) L)
  apply (div_le_iff₀ (show (0:ℝ)<10^10*L by positivity)).mpr
  change density S N*N^2 ≤ ((shortPairs S Q (10^9*D^9) N).card:ℝ)*(10^10*(L:ℝ))
  have heq : density S N*N^2=(S.card:ℝ)*N := by rw [← hd]; ring
  rw [heq]
  nlinarith only [hz,hz',mul_nonneg (Nat.cast_nonneg (shortPairs S Q (10^9*D^9) N).card) (Nat.cast_nonneg (α:=ℝ) L)]

theorem sharp_length_alternative (S : Finset ℕ) (N D : ℕ) (hS : S⊆Icc 1 N)
    (hD : 2≤D) (hbase : 10^9*loss D≤N) :
    (density S N)^3*N^2/(10^12*(loss D:ℝ)) ≤ (shortPairs S (stride D) (10^9*D^9) N).card ∨
    ∀ p (hp : p.Prime), 2*N<p → p<4*N →
      witness S N D p hp (density S N) ((density S N)^2/(10^14*(loss D:ℝ))) := by
  by_cases hsize : 10^13*(loss D:ℝ) ≤ (density S N)^2*N
  · exact quantitative_alternative S N D hS hD hsize
  let α := density S N
  let L := loss D
  have hL : 0<L := Nat.mul_pos (stride_pos _) (pow_pos (by omega : 0<D) 9)
  have hn : 0<N := by change 10^9*L≤N at hbase; omega
  have ⟨ha,hu,_⟩ := density_facts hS hn
  by_cases ht : α^3*N^2/(10^12*(L:ℝ)) ≤ (shortPairs S (stride D) (10^9*D^9) N).card
  · exact Or.inl ht
  right
  intro p hp hNp hpN
  by_contra hw
  have he := sparse_energy_budget hS hn hD hpN.le (le_of_not_ge hsize)
  have hr (e) (hle : e≤N/(10^9*loss D)) : 9*(S.card:ℝ)/10≤((starts S (stride D*e)).card:ℝ) := by
    apply endpoint_starts hS hD hp hNp hbase (dvd_mul_right _ _) _ (by positivity) he hw
    have hm := (Nat.le_div_iff_mul_le (show 0<10^9*loss D by dsimp [L] at hL; positivity)).mp hle
    simpa only [loss,mul_assoc,mul_left_comm,mul_comm] using hm
  apply ht
  apply le_trans _ (endpoint_count hS hD hbase hr)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hα₂ : α^2≤1^2 := by gcongr
  have hz := mul_le_mul_of_nonneg_right hα₂ (show 0≤α*(N:ℝ)^2*(L:ℝ) by positivity)
  change α^3*N^2*(10^10*(L:ℝ)) ≤ α*N^2*(10^12*(L:ℝ))
  nlinarith only [hz,show 0≤α*(N:ℝ)^2*(L:ℝ) by positivity]

/-- Exact necessary and sufficient positive interval length for the
universal alternative with the stated signed count and amplitude. -/
theorem sharp_length_iff {N D : ℕ} (hN : 0<N) (hD : 2≤D) :
    (∀ S⊆Icc 1 N, (density S N)^3*N^2/(10^12*(loss D:ℝ)) ≤
      (shortPairs S (stride D) (10^9*D^9) N).card ∨
      ∀ p (hp : p.Prime), 2*N<p → p<4*N →
        witness S N D p hp (density S N) ((density S N)^2/(10^14*(loss D:ℝ)))) ↔
      10^9*loss D≤N := by
  refine ⟨?_,fun hh S hS => sharp_length_alternative S N D hS hD hh⟩
  intro hall
  by_contra! hsmall
  obtain ⟨p,hp,hp₁,hp₂⟩ := ambient_prime hN
  have hL : 0<loss D := Nat.mul_pos (stride_pos D) (pow_pos (by omega : 0<D) 9)
  have hα := full_density hN
  have hpos : 0<(density (Icc 1 N) N)^2/(10^14*(loss D:ℝ)) := by rw [hα]; positivity
  obtain ⟨hc,hw⟩ := full_interval_obstruction hN hp hsmall hpos
  rcases hall (Icc 1 N) (fun _ hx => hx) with h|h
  · rw [hc,Nat.cast_zero,hα] at h
    exact (show 0<(1:ℝ)^3*N^2/(10^12*(loss D:ℝ)) by positivity).not_ge h
  · exact hw (h p hp hp₁ hp₂)

end Erdos142Ambient
