import GeneralLayers

namespace LTS142.Rulers
open Finset Filter

theorem attached_positive {P : ℤ} {k : ℕ} (hp : 0<P) (hk : 4≤k) (A : Ruler P)
    (H : ℤ → ℤ → Prop) (hh : ∀ j, PositiveFree k (H j)) :
    PositiveFree k (attached A H) := by
  intro x d hd hall
  obtain ⟨e,he⟩ := A.rigid x d fun i => by
    obtain ⟨j,hj,_⟩ := hall i.val (by have := i.isLt; omega)
    simp [hj]
  have he' : 0<e := by
    by_contra! hn
    have hm := mul_nonpos_of_nonneg_of_nonpos hp.le hn
    omega
  obtain ⟨j,hj,_⟩ := hall 0 (by omega)
  have h₀ : A.color x=some j := by simpa using hj
  apply hh j (x/P) e he'
  intro i hi
  obtain ⟨m,hm,hmem⟩ := hall i hi
  have heq : A.color (x+(i:ℤ)*d)=A.color x := by
    rw [he,show (i:ℤ)*(P*e)=P*((i:ℤ)*e) by ring,A.periodic]
  rw [heq,h₀] at hm
  cases hm
  simpa only [he,divide_step hp] using hmem

theorem palette_to_radius {N k P T : ℕ} (hp : 0<P) (hk : 4≤k)
    (R : Ruler P) (hR : Basis R T) (H : ℤ → ℤ → Prop) (hf : ∀ j, PositiveFree k (H j))
    (hc : ∀ x : ℤ, 0≤x → x≤N → ∃ j : ℤ, 0≤j ∧ j<(T:ℤ) ∧ ∀ z : ℤ, |z-x|≤1 → H j z) :
    localRadius k N≤P := by
  classical
  have hp' : (0:ℤ)<P := by exact_mod_cast hp
  let S := attached R H
  let A := (Icc 1 N).filter fun x : ℕ => S (x:ℤ)
  apply least_radius
  refine ⟨hp,A,filter_subset _ _,?_,?_⟩
  · apply (Erdos142Ambient.official_free_iff _ _ (by omega : 2≤k)).mpr
    intro x d hd hall
    apply attached_positive hp' hk R H hf (x:ℤ) (d:ℤ) (by exact_mod_cast hd)
    intro i hi
    have hh := (mem_filter.mp (show x+i*d∈A from hall i hi)).2
    simpa only [Nat.cast_add,Nat.cast_mul] using hh
  · intro x hx hx'
    have hlow : 0≤(x:ℤ)/(P:ℤ) := Int.ediv_nonneg (Nat.cast_nonneg _) hp'.le
    have hup : (x:ℤ)/(P:ℤ)≤N := (Int.ediv_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast (show x≤N by omega))
    obtain ⟨d,hd,hr,ha,hb⟩ := attached_local hp' R hR H x (hc _ hlow hup)
    refine ⟨d.toNat,by omega,by omega,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩⟩
    · rw [show ((x-d.toNat:ℕ):ℤ)=x-d by omega]; exact ha
    · rw [show ((x+d.toNat:ℕ):ℤ)=x+d by omega]; exact hb

/-- The local radius for any forbidden length at least four is bounded
at the square of the actual translate budget, with subpower overhead. -/
theorem all_length_radius_upper {N k : ℕ} (hn : 0<N) (hk : 4≤k) :
    localRadius k N≤(labelBudget k N)^2*squareOverhead (labelBudget k N) := by
  have hT : 0<labelBudget k N := by unfold labelBudget translateBudget; positivity
  obtain ⟨P,R,hp,hsize,hR⟩ := near_square_palette hT
  obtain ⟨H,hf,hc⟩ := optimum_layers hn hk
  exact (palette_to_radius hp hk R hR H hf hc).trans hsize

theorem length_cap {N k : ℕ} {A : Finset ℕ} (hA : A⊆Icc 1 N)
    (hf : (A:Set ℕ).IsAPOfLengthFree (k:ℕ)) : A.card≤Set.IsAPOfLengthFree.maxCard k N := by
  let C := {Finset.card T | (T : Finset ℕ) (_ : T⊆Icc 1 N) (_ : (T:Set ℕ).IsAPOfLengthFree (k:ℕ))}
  have hm : A.card∈C := ⟨A,hA,hf,rfl⟩
  apply le_csSup _ hm
  refine ⟨(Icc 1 N).card,?_⟩
  rintro i ⟨T,hT,_,rfl⟩; exact card_le_card hT

theorem radius_length_mono {k : ℕ} (hk : 4≤k) (N : ℕ) : localRadius k N≤localRadius 4 N := by
  obtain ⟨hb,A,hA,hf,hc⟩ := radius_spec 4 N
  apply least_radius
  refine ⟨hb,A,hA,?_,hc⟩
  apply (Erdos142Ambient.official_free_iff _ _ (by omega : 2≤k)).mpr
  intro x d hd hh
  exact (Erdos142Ambient.official_free_iff _ 4 (by decide)).mp hf x d hd fun i hi => hh i (by omega)

theorem all_length_radius_lower {k : ℕ} (hk : 4≤k) : ∀ᶠ N : ℕ in atTop,
    N^2≤36*localRadius k N*(Set.IsAPOfLengthFree.maxCard k N)^2 := by
  filter_upwards [four_radius_subpower 2,eventually_ge_atTop (36:ℕ)] with N hpow hn
  let B := localRadius k N
  obtain ⟨hb,A,hA,hf,hc⟩ := radius_spec k N
  have hs : B^2≤N := (Nat.pow_le_pow_left (radius_length_mono hk N) 2).trans hpow
  have hN : 6*B≤N := by
    by_cases h : 6≤B
    · have ht := Nat.mul_le_mul_right B h; nlinarith only [ht,hs]
    · omega
  exact (packing_density hb hN A hc).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (length_cap hA hf) _))

theorem budget_scaled {N k : ℕ} (hn : 0<N) (hk : 4≤k) :
    labelBudget k N * Set.IsAPOfLengthFree.maxCard k N≤20*N*(Nat.log 2 (N+1)+1) := by
  obtain ⟨K,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  obtain ⟨A,hA,_,he,_⟩ := Erdos142Ambient.official_extremizer hn (show 0<K by omega)
  let r := Set.IsAPOfLengthFree.maxCard (K+1) N
  have hr : r≤N := by have hh := card_le_card hA; simpa [← he,r] using hh
  have scale : ((2*N+1)/r+1)*r≤4*N := by
    have hh := Nat.div_mul_le_self (2*N+1) r
    rw [Nat.add_mul,one_mul]; omega
  have h := Nat.mul_le_mul_left (5*(Nat.log 2 (N+1)+1)) scale
  change 5*((Nat.log 2 (N+1)+1)*((2*N+1)/r+1))*r≤_
  nlinarith only [h]

/-- A finite upper comparison in terms of the actual extremal size. -/
theorem all_length_scaled_upper {N k : ℕ} (hn : 0<N) (hk : 4≤k) :
    localRadius k N*(Set.IsAPOfLengthFree.maxCard k N)^2≤
      (20*N*(Nat.log 2 (N+1)+1))^2*squareOverhead (labelBudget k N) := by
  have h₁ := Nat.mul_le_mul_right ((Set.IsAPOfLengthFree.maxCard k N)^2) (all_length_radius_upper hn hk)
  have h₂ := Nat.mul_le_mul_right (squareOverhead (labelBudget k N)) (Nat.pow_le_pow_left (budget_scaled hn hk) 2)
  nlinarith only [h₁,h₂]

end LTS142.Rulers
