import SeparatedGraft
import DyadicRadius

namespace LTS142.Gap
open Finset

theorem monotone_positive (k : ℕ) (hk : 2≤k) :
    Monotone (fun n : ℕ => extrem k (n+1)) := by
  intro a b hab
  obtain ⟨A,hA,hf,he,_⟩ := Erdos142Ambient.official_extremizer (N:=a+1) (by omega) (show 0<k-1 by omega)
  rw [show k-1+1=k by omega] at hf he
  change Set.IsAPOfLengthFree.maxCard k (a+1)≤_
  rw [← he]
  exact LTS142.Rulers.length_cap (fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (hA hx)).1,by
    have := (mem_Icc.mp (hA hx)).2; omega⟩) hf

theorem unbounded_prefix {k : ℕ} (hk : 2≤k) (G : ℕ) :
    ∃ L : ℕ, 0<L ∧ G≤extrem (k+1) L := by
  induction G with
  | zero => exact ⟨1,by decide,Nat.zero_le _⟩
  | succ G ih =>
    obtain ⟨L,hl,h⟩ := ih
    have hu := larger_from_prefix (M:=1) hl (by decide) hk
    have h1 := (LTS142.Rulers.extremal_range (N:=1) (by decide) hk).1
    change 0<extrem k 1 at h1
    exact ⟨2*L+1,by omega,by omega⟩

theorem growing_window_sum (f : ℕ → ℕ) (hm : Monotone f) (X h : ℕ) :
    ∑ i ∈ range X, (f (i+h)-f i) ≤ h*f (X+h) := by
  have telescope : (∑ i ∈ range X, f (i+h)) + ∑ j ∈ range h, f j =
        (∑ i ∈ range X, f i) + ∑ j ∈ range h, f (X+j) := by
    have h₁ := sum_range_add f h X
    have h₂ := sum_range_add f X h
    rw [Nat.add_comm h X] at h₁
    simpa only [Nat.add_comm h _,Nat.add_comm (∑ j ∈ range h, f j) _] using h₁.symm.trans h₂
  have rem : (∑ i ∈ range X, (f (i+h)-f i)) + ∑ i ∈ range X, f i = ∑ i ∈ range X, f (i+h) := by
    rw [←sum_add_distrib]; apply sum_congr rfl
    intro i _; exact Nat.sub_add_cancel (hm (by omega))
  have last := sum_le_sum (s:=range h) (f:=fun j => f (X+j)) (g:=fun _ => f (X+h))
    (fun j hj => hm (by have := mem_range.mp hj; omega))
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at last
  omega

noncomputable def badLengths (k G X : ℕ) : Finset ℕ :=
  (range X).filter (fun n => extrem (k+1) n<extrem k n+G)

/-- Count every exceptional interval length in [0,X). The factor B can
be taken as r_(k+1)(L)−G+1 when the graft has at least G points. -/
theorem finite_gap_bound {k L G B : ℕ} (hk : 2≤k) (hl : 0<L) (hbudget : G+B≤extrem (k+1) L+1)
    (X : ℕ) :
    B*(badLengths k G X).card≤B*(2*L+1)+2*L*extrem k (X+2*L+1) := by
  classical
  let h := 2*L
  let f (n : ℕ) := extrem k (n+1)
  have hmono : Monotone f := monotone_positive k hk
  let D := (range X).filter (fun i => f i+extrem (k+1) L<f (i+h)+G)
  have hs (i : ℕ) (hi : i∈D) : B≤f (i+h)-f i := by
    have hh := (mem_filter.mp hi).2
    have hmi := hmono (Nat.le_add_right i h)
    omega
  have total := sum_le_sum (s:=D) (f:=fun _ => B) (g:=fun i => f (i+h)-f i) hs
  have hb := sum_le_sum_of_subset_of_nonneg (f:=fun i => f (i+h)-f i) (filter_subset _ _ : D⊆range X)
    (fun _ _ _ => Nat.zero_le _)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at total
  have capped := (total.trans hb).trans (growing_window_sum f hmono X h)
  have sub : badLengths k G X⊆range (h+1) ∪ D.image (fun i => i+h+1) := by
    intro n hn
    obtain ⟨hn',he⟩ := mem_filter.mp hn
    by_cases hlo : n<h+1
    · exact mem_union_left _ (mem_range.mpr hlo)
    · let i := n-(h+1)
      have eq : i+h+1=n := by dsimp [i]; omega
      have gr := larger_from_prefix (M:=i+1) hl (by omega) hk
      change extrem (k+1) L+f i≤extrem (k+1) (h+(i+1)) at gr
      rw [show h+(i+1)=n by omega] at gr
      have hi : i∈D := mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hn'; dsimp [i]; omega),by
        change f i+extrem (k+1) L<extrem k (i+h+1)+G; rw [eq]; omega⟩
      exact mem_union_right _ (mem_image.mpr ⟨i,hi,eq⟩)
  have size := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at size
  have hc : (D.image (fun i => i+h+1)).card≤D.card := card_image_le
  have scale := Nat.mul_le_mul_left B (show (badLengths k G X).card≤h+1+D.card by omega)
  rw [Nat.mul_add] at scale
  change B*(badLengths k G X).card≤B*(h+1)+h*f (X+h)
  rw [Nat.mul_comm D.card B] at capped
  omega

end LTS142.Gap
