import StandardPhase
import RealFrameBounds

/-! A finite quantitative alternative for every subset of an integer interval.
The first conclusion counts actual ordered, nonconstant integer progressions.
The second uses the standard complex exponential at every indicated prime.
The closed major arcs include endpoints. -/

namespace Erdos142Ambient
open Finset Erdos142Fourier Erdos142Direct Erdos142Arcs Erdos142Window

noncomputable def density (S : Finset ℕ) (N : ℕ) : ℝ := S.card/(N:ℝ)

def loss (D : ℕ) := stride D * D^9

def witness (S : Finset ℕ) (N D p : ℕ) (hp : p.Prime) (α threshold : ℝ) : Prop :=
  let : NeZero p := ⟨hp.ne_zero⟩
  ∃ j : ZMod p, j ∉ modes D (N/D^4) ∧
    threshold ≤ ‖balancedCoeff (standardCharacter p) (liftSet p S) (interval p N) α j‖

theorem count_of_no_witness {S : Finset ℕ} {N D p : ℕ}
    (hS : S⊆Icc 1 N) (hD : 2≤D) (hp : p.Prime) (hNp : 2*N<p) (hpN : p<4*N)
    {α : ℝ} (hα : 0≤α) (hu : α≤1) (hd : (N:ℝ)*α=S.card)
    (hsz : 10^13*(loss D:ℝ) ≤ α^2*N)
    (hnw : ¬ witness S N D p hp α (α^2/(10^14*(loss D:ℝ)))) :
    α^3*N^2/(10^12*(loss D:ℝ)) ≤ (shortPairs S (stride D) (10^9*D^9) N).card := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let Q := stride D
  let L := loss D
  let m := N/(10^9*L)
  let m₀ := N/D^4
  let U := modes (p:=p) D m₀
  let χ := standardCharacter p
  let A := liftSet p S
  let I := interval p N
  let c := balancedCoeff χ A I α
  let v := grid p m Q
  let M := smoothModel χ I α (low U c)
  let δ : ℝ := S.card/(p:ℝ)
  let s : ℝ := α^2/(10^14*(L:ℝ))
  have hQ : 0<Q := stride_pos D
  have hLnat : 0<L := Nat.mul_pos hQ (pow_pos (by omega : 0<D) _)
  have hL : 0<(L:ℝ) := by exact_mod_cast hLnat
  have hs : 0≤s := by dsimp [s]; positivity
  have hN : N<p := by omega
  have hNpos : 0<N := by omega
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have hsize : 10^13*L≤N := by
    have hsq : α^2 ≤ 1^2 := by gcongr
    have hmul := mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg (α:=ℝ) N)
    have hn : 10^13*(L:ℝ)≤N := by nlinarith only [hsz,hmul]
    exact_mod_cast hn
  have sc : ScaleFacts N D Q p m m₀ := scales hD hQ hNp hsize
  have hm : 0<(m:ℝ) := by exact_mod_cast sc.mpos
  have hwin : (N:ℝ)≤2*10^9*(L:ℝ)*m := by exact_mod_cast sc.length_lower
  have hp₂ : 2*(N:ℝ) ≤ p := by exact_mod_cast hNp.le
  have hp₄ : (p:ℝ) ≤ 4*N := by exact_mod_cast hpN.le
  have hδ : 0≤δ := by dsimp [δ]; positivity
  have hmean : (p:ℝ)*δ=S.card := by dsimp [δ]; field_simp
  have hden : α≤4*δ := by
    apply le_of_mul_le_mul_left (a := (p:ℝ)) _ hp'
    have hz := mul_le_mul_of_nonneg_right hp₄ hα
    nlinarith only [hz,hd,hmean]
  have hbound (n) (hn : n∈S) : n≤N := (mem_Icc.mp (hS hn)).2
  have hAc : A.card=S.card := card_lift S fun n hn => (hbound n hn).trans_lt hN
  have hIc : I.card=N := card_interval hN
  have hAI : A⊆I := fun _ hx => (mem_lift ..).mpr (hS ((mem_lift ..).mp hx))
  have ⟨hcoeff,Ef,Ea⟩ := coeff_bounds χ A I hAI α δ hα hu (by rwa [hIc,hAc])
    (by rwa [hAc]) (by rwa [hIc])
  have hunit (k : ℕ) (hk : 0<k) (hlt : k<p) : IsUnit (k:ZMod p) := by
    apply (ZMod.isUnit_iff_coprime ..).mpr
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    exact hlt.not_ge (Nat.le_of_dvd hk h)
  have hv : Function.Injective v := grid_injective (hunit Q hQ sc.qltp) sc.mlep
  have h₂ : IsUnit (2:ZMod p) := by
    have hbig := sc.pbig
    exact_mod_cast hunit 2 (by decide) (by omega)
  have hhigh (j) : ‖high U c j‖ ≤ s := by
    by_cases hj : j∈U
    · simpa [high,hj] using hs
    · simp only [high,if_neg hj]
      exact le_of_lt (lt_of_not_ge fun h => hnw ⟨j,hj,h⟩)
  have hU (j) : -j∈U ↔ j∈U := modes_neg ..
  have hid (x) : ((ind A x-M x:ℝ):ℂ)=wave χ (high U c) x := (split_model_ident χ A I U α hU x).1
  have hres : s*(p*m) ≤ (m:ℝ)^2*(α/10000) := by
    have hh := small_residual_constants hL hm hα hu hs hp₄ hwin (show s≤α^2/(10^14*(L:ℝ)) from le_rfl)
    have ht := mul_le_mul_of_nonneg_right ((div_le_iff₀ hm).mp hh) hm.le
    nlinarith only [ht]
  have hclose (i j : Fin m) (x : ZMod p) (n : ℕ) (hn : n≤2) :=
    smooth_close χ sc hD hp hpN.le hN (fun _ h₁ h₂ => dvd_stride h₁ h₂)
      (generator_bound sc.pbig) rfl c (high U c) (ind A) α s hα hcoeff hhigh hres hv hid i j x n hn
  have hmraw : (m:ℝ)^2*((p:ℝ)*δ^3/10) ≤ realFrames v M := by
    apply pair_model_lower v M (average v (ind A)) (badCenters N (2*Q*m)) α δ hα hδ hden
    · exact average_nonneg _ _ (ind_nonneg _)
    · rw [average_sum sc.mpos, sum_ind, hAc,hmean]
    · exact bad_fraction sc hNp.le (by omega)
    · intro i j x
      exact ⟨by simpa only [Nat.cast_zero,zero_mul,add_zero] using hclose i j x 0 (by decide),
        by simpa only [Nat.cast_one,one_mul] using hclose i j x 1 (by decide),
        by simpa only [Nat.cast_ofNat] using hclose i j x 2 (by decide)⟩
  have herm := model_change χ v hv h₂ A I U hU α δ s hs hhigh Ef Ea
  have hdiag := pair_occupancy_budget v hv A (withDiagonal S Q (10^9*D^9) N)
    (grid_frame_mem S hbound hNp (by positivity) sc.step_budget)
  have hcard : ((withDiagonal S Q (10^9*D^9) N).card:ℝ) ≤
      (shortPairs S Q (10^9*D^9) N).card + (S.card:ℝ) := by exact_mod_cast diagonal_card S Q (10^9*D^9) N
  apply divide_frame_budgets (s:=s) (A:=realFrames v (ind A)) (M:=realFrames v M)
    (by exact_mod_cast hNpos) ⟨hp₂,hp₄⟩ hm hL hα hδ hden hsz hwin hmraw herm
  · rw [mul_comm δ, hmean]
    exact hdiag.trans (mul_le_mul_of_nonneg_left hcard hm.le)
  · exact le_rfl


theorem density_facts {S : Finset ℕ} {N : ℕ} (hS : S⊆Icc 1 N) (hN : 0<N) :
    0≤density S N ∧ density S N≤1 ∧ (N:ℝ)*density S N=S.card := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hcard : S.card≤N := by simpa using card_le_card hS
  unfold density
  refine ⟨by positivity,?_,by field_simp⟩
  apply (div_le_iff₀ hn).mpr
  simpa only [one_mul] using (show (S.card:ℝ)≤N by exact_mod_cast hcard)

/-- The uniform alternative. The integer count is independent of the ambient prime. -/
theorem quantitative_alternative (S : Finset ℕ) (N D : ℕ)
    (hS : S⊆Icc 1 N) (hD : 2≤D)
    (hsize : 10^13*(loss D:ℝ) ≤ (density S N)^2*N) :
    (density S N)^3*N^2/(10^12*(loss D:ℝ)) ≤ (shortPairs S (stride D) (10^9*D^9) N).card ∨
    ∀ p (hp : p.Prime), 2*N<p → p<4*N →
      witness S N D p hp (density S N) ((density S N)^2/(10^14*(loss D:ℝ))) := by
  have hL : 0<loss D := Nat.mul_pos (stride_pos _) (pow_pos (by omega : 0<D) _)
  have hN : 0<N := by
    by_contra! hh
    have he : N=0 := by omega
    rw [he,Nat.cast_zero,mul_zero] at hsize
    have : 0<(loss D:ℝ) := by exact_mod_cast hL
    linarith
  have ⟨ha,hu,hd⟩ := density_facts hS hN
  by_cases ht : (density S N)^3*N^2/(10^12*(loss D:ℝ)) ≤ (shortPairs S (stride D) (10^9*D^9) N).card
  · exact Or.inl ht
  right
  intro p hp hNp hpN
  by_contra hw
  exact ht (count_of_no_witness hS hD hp hNp hpN ha hu hd hsize hw)

/-- The original constants in the campaign's published finite statement. -/
theorem original_quantitative_alternative (S : Finset ℕ) (N D : ℕ)
    (hS : S⊆Icc 1 N) (hD : 2≤D)
    (hsize : 10^19*(loss D:ℝ) ≤ (density S N)^2*N) :
    (density S N)^3*N^2/(10^17*(loss D:ℝ)) ≤ (shortPairs S (stride D) (10^9*D^9) N).card ∨
    ∀ p (hp : p.Prime), 2*N<p → p<4*N →
      witness S N D p hp (density S N) ((density S N)^2/(10^27*(loss D:ℝ))) := by
  have hL : 0<(loss D:ℝ) := by
    exact_mod_cast Nat.mul_pos (stride_pos D) (pow_pos (by omega : 0<D) 9)
  have ha : 0≤density S N := by unfold density; positivity
  have hs : 10^13*(loss D:ℝ) ≤ (density S N)^2*N := by linarith only [hsize,hL]
  rcases quantitative_alternative S N D hS hD hs with ht|hw
  · left
    apply le_trans _ ht
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hL])
  right
  intro p hp h₁ h₂
  obtain ⟨j,hj,hcoeff⟩ := hw p hp h₁ h₂
  exact ⟨j,hj,(div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hL])).trans hcoeff⟩

end Erdos142Ambient
