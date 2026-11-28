import AmbientAlternative

/-! Stability under removal of vertices, with both balanced densities
computed in the same original interval. -/
namespace Erdos142Ambient
open Finset Erdos142Fourier Erdos142Window Erdos142Direct
variable {p : ℕ} [NeZero p]

theorem hat_sub (χ : Character p) (a b : ZMod p → ℂ) (j : ZMod p) :
    hat χ a j-hat χ b j=hat χ (fun x => a x-b x) j := by
  simp [hat,sub_mul,sum_sub_distrib,mul_sub]

theorem ind_sdiff {A B : Finset (ZMod p)} (h : B⊆A) (x : ZMod p) :
    ind A x-ind B x=ind (A\B) x := by
  by_cases hx : x∈B
  · simp [ind,hx,h hx]
  · simp [ind,hx]

theorem balanced_delete_bound (χ : Character p) {A B I : Finset (ZMod p)} (hBA : B⊆A)
    {α β : ℝ} (hβα : β≤α) (hden : (I.card:ℝ)*(α-β)=(A\B).card) (j : ZMod p) :
    ‖balancedCoeff χ A I α j-balancedCoeff χ B I β j‖ ≤ 2*((A\B).card:ℝ)/p := by
  unfold balancedCoeff
  rw [hat_sub]
  apply (hat_l1 χ _ _).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h (x : ZMod p) :
      ‖((ind A x-α*ind I x:ℝ):ℂ)-((ind B x-β*ind I x:ℝ):ℂ)‖ ≤
        ind (A\B) x + (α-β)*ind I x := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rw [show ind A x-α*ind I x-(ind B x-β*ind I x)=(ind A x-ind B x)-(α-β)*ind I x by ring,
      ind_sdiff hBA]
    exact (abs_sub ..).trans_eq (by rw [abs_of_nonneg (ind_nonneg ..),
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hβα) (ind_nonneg ..))])
  apply (sum_le_sum fun x _ => h x).trans
  rw [sum_add_distrib,← mul_sum,sum_ind,sum_ind,mul_comm (α-β),hden]
  linarith

theorem density_delete {S T : Finset ℕ} {N : ℕ} (hS : S⊆Icc 1 N) (hT : T⊆S) (hn : 0<N) :
    density T N ≤ density S N ∧
      (N:ℝ)*(density S N-density T N)=(S\T).card := by
  have hs := (density_facts hS hn).2.2
  have ht := (density_facts (hT.trans hS) hn).2.2
  have hc := card_sdiff_add_card_eq_card hT
  have hr : ((S\T).card:ℝ)+T.card=S.card := by exact_mod_cast hc
  constructor
  · unfold density
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hT) (Nat.cast_nonneg _)
  · linarith only [hs,ht,hr]

theorem interval_delete_bound {S T : Finset ℕ} {N : ℕ} (hS : S⊆Icc 1 N) (hT : T⊆S)
    (hN : N<p) (hn : 0<N) (j : ZMod p) :
    ‖balancedCoeff (standardCharacter p) (liftSet p S) (interval p N) (density S N) j -
      balancedCoeff (standardCharacter p) (liftSet p T) (interval p N) (density T N) j‖ ≤
      2*((S\T).card:ℝ)/p := by
  obtain ⟨hβα,hden⟩ := density_delete hS hT hn
  have hBA : liftSet p T⊆liftSet p S := fun _ hx => (mem_lift ..).mpr (hT ((mem_lift ..).mp hx))
  have hdiff : liftSet p S\liftSet p T=liftSet p (S\T) := by ext x; simp
  have hc : (liftSet p S\liftSet p T).card=(S\T).card := by
    rw [hdiff]
    apply card_lift
    intro x hx
    exact (mem_Icc.mp (hS (mem_sdiff.mp hx).1)).2.trans_lt hN
  have he := balanced_delete_bound (standardCharacter p) (I:=interval p N) hBA hβα
    (by simpa only [card_interval hN,hc] using hden) j
  simpa only [hc] using he

end Erdos142Ambient
