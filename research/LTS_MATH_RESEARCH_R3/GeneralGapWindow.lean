import ExtremalSubadd

namespace LTS142.Gap
open Finset

noncomputable def badAt (k G a X : ℕ) : Finset ℕ :=
  (range X).filter (fun i => extrem (k+1) (a+i)<extrem k (a+i)+G)

/-- Uniform in the starting point a. Subadditivity of the extremal
number controls the total growth of rₖ on any translated interval. -/
theorem uniform_at {k L G B : ℕ} (hk : 2≤k) (hl : 0<L) (hbudget : G+B≤extrem (k+1) L+1)
    (a X : ℕ) :
    B*(badAt k G a X).card≤B*(2*L+1)+2*L*extrem k (X+2*L) := by
  classical
  let h := 2*L
  let f (i : ℕ) := extrem k (a+i+1)
  have hm : Monotone f := by
    intro i j hij; apply monotone_positive k hk (Nat.add_le_add_left hij a)
  let D := (range X).filter fun i => f i+extrem (k+1) L<f (i+h)+G
  have bound (i : ℕ) (hi : i∈D) : B≤f (i+h)-f i := by
    have := (mem_filter.mp hi).2; have := hm (Nat.le_add_right i h); omega
  have sumD := sum_le_sum (s:=D) (f:=fun _ => B) (g:=fun i => f (i+h)-f i) bound
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at sumD
  have sr := sum_le_sum_of_subset_of_nonneg (f:=fun i => f (i+h)-f i)
    (filter_subset _ _ : D⊆range X) (fun _ _ _ => Nat.zero_le _)
  have capped := (sumD.trans sr).trans (window_variation f hm X h)
  have var : f (X+h)-f 0≤extrem k (X+h) := by
    dsimp only [f]; simp only [Nat.add_zero]
    have z := subadditive (M:=a+1) (N:=X+h) hk (by omega)
    rw [show a+1+(X+h)=a+(X+h)+1 by omega] at z
    omega
  have hn := capped.trans (Nat.mul_le_mul_left _ var)
  have sub : badAt k G a X⊆range (h+1) ∪ D.image (fun i => i+h+1) := by
    intro j hj; obtain ⟨hr,he⟩ := mem_filter.mp hj
    by_cases lt : j<h+1
    · exact mem_union_left _ (mem_range.mpr lt)
    · let i := j-(h+1)
      have e : i+h+1=j := by dsimp [i]; omega
      have gr := larger_from_prefix (M:=a+i+1) hl (by omega) hk
      change extrem (k+1) L+f i≤extrem (k+1) (h+(a+i+1)) at gr
      rw [show h+(a+i+1)=a+j by omega] at gr
      have hi : i∈D := mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hr; dsimp [i]; omega),by
        change f i+extrem (k+1) L<extrem k (a+(i+h)+1)+G
        rw [show a+(i+h)+1=a+j by omega]; omega⟩
      exact mem_union_right _ (mem_image.mpr ⟨i,hi,e⟩)
  have sz := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at sz
  have hc : (D.image (fun i => i+h+1)).card≤D.card := card_image_le
  have scale := Nat.mul_le_mul_left B (show (badAt k G a X).card≤h+1+D.card by omega)
  rw [Nat.mul_add] at scale
  change B*(badAt k G a X).card≤B*(h+1)+h*extrem k (X+h)
  rw [Nat.mul_comm D.card B] at hn
  omega

end LTS142.Gap
