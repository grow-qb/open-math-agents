import WeightedIndependence
import MinimizerTransfer
namespace LTS142.Minimizers
open Finset
variable {S : Finset ℕ} {N : ℕ}

theorem maximum_simplex_weight (sn : S.Nonempty) :
    ∃ w : S → ℝ, (∀ i, 0≤w i) ∧ population w=1 ∧ (addRothNumber S:ℝ)^2*cubic N w=4 := by
  classical
  obtain ⟨B,sub,hc,hf⟩ := addRothNumber_spec S
  have bn : B.Nonempty := by
    obtain ⟨x,hx⟩ := sn
    have one : ThreeAPFree (({x}:Finset ℕ):Set ℕ) := by simpa using threeAPFree_singleton x
    have lower := one.le_addRothNumber (singleton_subset_iff.mpr hx)
    rw [card_singleton,←hc] at lower; exact card_pos.mp (by omega)
  let b : ℝ := B.card
  have bp : 0<b := by dsimp [b]; exact_mod_cast card_pos.mpr bn
  let ω (i : S) := decide (i.val∈B)
  have kept : keep ω=B := by
    ext x; constructor
    · intro h; obtain ⟨i,hi,rfl⟩ := mem_image.mp h; simpa [ω] using (mem_filter.mp hi).2
    · intro hx; let i : S := ⟨x,sub hx⟩
      exact (keep_mem ω i).2 (by simp [ω,i,hx])
  let w (i : S) := bit (ω i)/b
  have bitpos (i : S) : 0≤bit (ω i) := by unfold bit; split <;> norm_num
  have pop := pop_keep ω
  rw [kept] at pop; change (∑ i, bit (ω i))=b at pop
  have diag : diagonal w=1/b^2 := by
    have one (i : S) : (w i)^3=bit (ω i)/b^3 := by cases h : ω i <;> simp [w,h,bit,div_pow]
    unfold diagonal; simp_rw [one]; simp only [div_eq_mul_inv,←sum_mul,pop]; field_simp [bp.ne']
  have zero := edge_keep (N:=N) ω
  rw [kept,free_count_zero hf,card_empty,Nat.cast_zero] at zero
  have edgezero : edges univ (@edge N S) w=0 := by
    have scale (j : AP N S) : (∏ i∈edge j, w i)=(∏ i∈edge j, bit (ω i))/b^3 := by
      rw [prod_edge,prod_edge]; dsimp [w]; ring
    unfold edges at zero ⊢; simp_rw [scale]; simp only [div_eq_mul_inv,←sum_mul,zero,zero_mul]
  refine ⟨w,fun i => div_nonneg (bitpos i) bp.le,?_,?_⟩
  · unfold population; dsimp only [w]; simp only [div_eq_mul_inv,←sum_mul,pop,mul_inv_cancel₀ bp.ne']
  · rw [←hc,cubic,diag,edgezero,mul_zero,add_zero]; change b^2*(4*(1/b^2))=4; field_simp [bp.ne']

theorem simplex_minimum (hN : ∀ x∈S, x≤N) (sn : S.Nonempty) :
    IsLeast {c : ℝ | ∃ w : S → ℝ, (∀ i, 0≤w i) ∧ population w=1 ∧ c=cubic N w}
      (4/(addRothNumber S:ℝ)^2) := by
  obtain ⟨v,hv,sv,eq⟩ := maximum_simplex_weight (N:=N) sn
  have bp : 0<(addRothNumber S:ℝ)^2 := by
    by_contra! no; have z := le_antisymm no (sq_nonneg _); rw [z,zero_mul] at eq; norm_num at eq
  refine ⟨⟨v,hv,sv,(div_eq_iff bp.ne').mpr (by simpa [mul_comm] using eq.symm)⟩,?_⟩
  rintro c ⟨w,hw,sw,rfl⟩
  exact (div_le_iff₀ bp).mpr (by simpa [mul_comm] using cubic_simplex_bound hN w hw sw)

theorem extraction_iff_weight {K : ℝ} (hK : 0≤K) (hN : ∀ x∈S, x≤N) (sn : S.Nonempty) :
    (S.card:ℝ)^3≤K*(N:ℝ)*(addRothNumber S:ℝ)^2 ↔
    ∃ w : S → ℝ, (∀ i, 0≤w i) ∧ population w=1 ∧ (S.card:ℝ)^3*cubic N w≤4*K*(N:ℝ) := by
  obtain ⟨v,hv,sv,eq⟩ := maximum_simplex_weight (N:=N) sn
  have bp : 0<(addRothNumber S:ℝ)^2 := by
    by_contra! no; have z := le_antisymm no (sq_nonneg _); rw [z,zero_mul] at eq; norm_num at eq
  constructor
  · intro h; refine ⟨v,hv,sv,?_⟩
    apply le_of_mul_le_mul_left (a:=(addRothNumber S:ℝ)^2) _ bp
    calc _ = (S.card:ℝ)^3*((addRothNumber S:ℝ)^2*cubic N v) := by ring
         _ = (S.card:ℝ)^3*4 := by rw [eq]
         _ ≤ _ := by nlinarith only [h]
  · rintro ⟨w,hw,sw,score⟩
    have lower := mul_le_mul_of_nonneg_left (cubic_simplex_bound hN w hw sw) (show 0≤(S.card:ℝ)^3 by positivity)
    have upper := mul_le_mul_of_nonneg_left score bp.le
    nlinarith only [lower,upper]
end LTS142.Minimizers
