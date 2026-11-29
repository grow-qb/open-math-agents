import RadiusComparison

namespace LTS142.Rulers
open Finset Filter

def blockMembers (A : Finset ℕ) (B i : ℕ) := A.filter fun y => 3*i*B<y ∧ y≤3*(i+1)*B

/-- Each block of length 3B must contain enough vertices to supply B
distinct local target sums. -/
theorem block_pairs {N B i : ℕ} (hB : 0<B) (hN : 3*(i+1)*B≤N) (A : Finset ℕ)
    (hc : ∀ x : ℕ, B≤x → x+B≤N → ∃ d : ℕ, 0<d ∧ d<B ∧ x-d∈A ∧ x+d∈A) :
    B≤(blockMembers A B i).card^2 := by
  classical
  let l := 3*i*B
  let C := blockMembers A B i
  let T := Ico (l+B) (l+2*B)
  have he : 3*(i+1)*B=l+3*B := by dsimp [l]; ring
  have sub : T⊆(C×ˢC).image (fun p : ℕ×ℕ => (p.1+p.2)/2) := by
    intro x hx
    obtain ⟨hl,hu⟩ := mem_Ico.mp hx
    obtain ⟨d,hd,hd',ha,hb⟩ := hc x (by omega) (by omega)
    have h₁ : x-d∈C := mem_filter.mpr ⟨ha,by change l<_ ∧ _≤3*(i+1)*B; omega⟩
    have h₂ : x+d∈C := mem_filter.mpr ⟨hb,by change l<_ ∧ _≤3*(i+1)*B; omega⟩
    exact mem_image.mpr ⟨(x-d,x+d),mem_product.mpr ⟨h₁,h₂⟩,by dsimp; omega⟩
  have hsize : T.card=B := by dsimp [T]; rw [Nat.card_Ico]; omega
  have bound := (card_le_card sub).trans card_image_le
  rwa [hsize,card_product,← pow_two] at bound

theorem member_blocks_disjoint (A : Finset ℕ) (B : ℕ) {i j : ℕ} (hne : i≠j) :
    Disjoint (blockMembers A B i) (blockMembers A B j) := by
  apply disjoint_left.mpr
  intro y hi hj
  have h₁ := (mem_filter.mp hi).2
  have h₂ := (mem_filter.mp hj).2
  rcases lt_or_gt_of_ne hne with h|h
  · have hh := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 3 (show i+1 ≤ j by omega))
    omega
  · have hh := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 3 (show j+1 ≤ i by omega))
    omega

/-- The optimal local radius is at least a constant times the square of
the reciprocal density, once six radii fit in the interval. -/
theorem packing_density {N B : ℕ} (hB : 0<B) (hN : 6*B≤N) (A : Finset ℕ)
    (hc : ∀ x : ℕ, B≤x → x+B≤N → ∃ d : ℕ, 0<d ∧ d<B ∧ x-d∈A ∧ x+d∈A) :
    N^2≤36*B*A.card^2 := by
  classical
  let k := N/(3*B)
  have hp : 0<3*B := by omega
  have hk : 0<k := Nat.div_pos (by omega) hp
  have fit : k*(3*B)≤N := Nat.div_mul_le_self ..
  have fit' : N< (k+1)*(3*B) := (Nat.div_lt_iff_lt_mul hp).mp (by dsimp [k]; omega)
  have room : N≤6*B*k := by
    have ha := Nat.mul_le_mul_right (3*B) (show k+1≤2*k by omega)
    nlinarith only [ha,fit']
  have hex : (range k).Nonempty := ⟨0,mem_range.mpr hk⟩
  obtain ⟨i,hi,hmin⟩ := (range k).exists_min_image (fun j => (blockMembers A B j).card) hex
  let s := (blockMembers A B i).card
  have hfit := Nat.mul_le_mul_right (3*B) (show i+1≤k from mem_range.mp hi)
  have hs : B≤s^2 := block_pairs hB (by nlinarith only [hfit,fit]) A hc
  have hsum := sum_le_sum (s:=range k) (f:=fun _ => s) (g:=fun j => (blockMembers A B j).card) hmin
  have hd : (range k : Set ℕ).PairwiseDisjoint (blockMembers A B) :=
    fun i _ j _ h => member_blocks_disjoint A B h
  have hsub : (range k).biUnion (blockMembers A B)⊆A := by
    intro v hv
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp hj).1
  have hcard : k*s≤A.card := by
    simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id,← card_biUnion hd] using
      hsum.trans (by rw [← card_biUnion hd]; exact card_le_card hsub)
  have h₁ := Nat.pow_le_pow_left room 2
  have h₂ := Nat.mul_le_mul_left (36*B*k^2) hs
  have h₃ := Nat.mul_le_mul_left (36*B) (Nat.pow_le_pow_left hcard 2)
  nlinarith only [h₁,h₂,h₃]

theorem four_quadratic_radius : ∀ᶠ N : ℕ in atTop,
    N^2≤36*localRadius 4 N*(Set.IsAPOfLengthFree.maxCard 4 N)^2 := by
  filter_upwards [four_radius_subpower 2,eventually_ge_atTop (36:ℕ)] with N hpow hn
  let B := localRadius 4 N
  obtain ⟨hb,A,hA,hf,hc⟩ := radius_spec 4 N
  have hN : 6*B≤N := by
    change B^2≤N at hpow
    by_cases hh : 6≤B
    · have ht := Nat.mul_le_mul_right B hh; nlinarith only [ht,hpow]
    · omega
  have h := packing_density hb hN A hc
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (four_cap hA hf) _))

end LTS142.Rulers
