import DifferenceClique

namespace LTS142.Rectangles
open Finset SimpleGraph LTS142.Rulers

def clashes (A T : Finset ℤ) (s : ℤ) : Finset (ℤ×ℤ) :=
  (T×ˢT).filter fun w => s+w.1-w.2∉A

/-- An incomplete difference block still forces a large three-free subset.
Every missing ordered difference is charged in at most two orientations. -/
theorem local_defect {A T : Finset ℤ} {s : ℤ} {b : ℕ} (hs : s∈A)
    (hf : NoFour (·∈A)) (ha : AlphaBound A b) (hb : 0<b) :
    T.card^2≤b*(T.card+2*(clashes A T s).card) := by
  classical
  let G := diffGraph A T s
  let : DecidableRel G.Adj := Classical.decRel _
  let D := (univ : Finset (↑T × ↑T)).filter (fun w => ¬G.Adj w.1 w.2)
  let F := clashes A T s
  let U := T.image (fun x => (x,x)) ∪ F ∪ F.image Prod.swap
  have into : D.card≤U.card := by
    apply card_le_card_of_injOn (fun w : ↑T × ↑T => (w.1.val,w.2.val))
    · intro w hw
      have h := (mem_filter.mp hw).2
      change ¬(w.1≠w.2 ∧ s+w.1.val-w.2.val∈A ∧ s+w.2.val-w.1.val∈A) at h
      by_cases eq : w.1=w.2
      · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨w.1.val,w.1.property,by dsimp; rw [eq]⟩))
      by_cases h1 : s+w.1.val-w.2.val∈A
      · have h2 : s+w.2.val-w.1.val∉A := fun hz => h ⟨eq,h1,hz⟩
        exact mem_union_right _ (mem_image.mpr ⟨(w.2.val,w.1.val),mem_filter.mpr
          ⟨mem_product.mpr ⟨w.2.property,w.1.property⟩,h2⟩,rfl⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨mem_product.mpr ⟨w.1.property,w.2.property⟩,h1⟩))
    · intro u _ v _ eq
      exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))
  have hu : U.card≤T.card+2*F.card := by
    have h1 := card_union_le (T.image fun x => (x,x)) F
    have h2 := card_union_le ((T.image fun x => (x,x)) ∪ F) (F.image Prod.swap)
    have h3 : (F.image Prod.swap).card≤F.card := card_image_le
    have h4 : (T.image fun x => (x,x)).card≤T.card := card_image_le
    dsimp only [U]
    omega
  have tur := turan_nonedge G hb (difference_clique_free hs hf ha)
  change (Fintype.card (↑T))^2≤b*D.card at tur
  rw [Fintype.card_coe] at tur
  exact tur.trans (Nat.mul_le_mul_left b (into.trans hu))

def goodPairs (A B C : Finset ℤ) : Finset (ℤ×ℤ) :=
  (B×ˢC).filter fun w => w.1+w.2∈A

def badPairs (A B C : Finset ℤ) : Finset (ℤ×ℤ) :=
  (B×ˢC).filter fun w => w.1+w.2∉A

def row (B C : Finset ℤ) (s : ℤ) := B.filter fun u => s-u∈C

theorem sum_rows (A B C : Finset ℤ) :
    ∑ s ∈ A, (row B C s).card = (goodPairs A B C).card := by
  classical
  rw [←card_sigma]
  apply card_nbij' (fun w : (s : ℤ) × ℤ => (w.2,w.1-w.2))
    (fun w : ℤ×ℤ => ⟨w.1+w.2,w.1⟩)
  · rintro ⟨s,u⟩ h
    obtain ⟨hs,hr⟩ := mem_sigma.mp h
    obtain ⟨hb,hc⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hb,hc⟩,by simpa using hs⟩
  · rintro ⟨u,c⟩ h
    obtain ⟨hp,ha⟩ := mem_filter.mp h
    obtain ⟨hb,hc⟩ := mem_product.mp hp
    exact mem_sigma.mpr ⟨ha,mem_filter.mpr ⟨hb,by simpa using hc⟩⟩
  · rintro ⟨s,u⟩ _; simp
  · rintro ⟨u,c⟩ _; simp

/-- A bad cross-pair can be charged once for each possible partner in the
smaller side of the rectangle. The exact overlap bound can be smaller. -/
theorem sum_clashes (A B C : Finset ℤ) :
    ∑ s ∈ A, (clashes A (row B C s) s).card ≤
      (badPairs A B C).card*min B.card C.card := by
  classical
  rw [←card_sigma]
  let D := A.sigma fun s => clashes A (row B C s) s
  let F := badPairs A B C
  have parts (w : (s : ℤ) × (ℤ×ℤ)) (hw : w∈D) :
      (w.2.1,w.1-w.2.2)∈F ∧ w.2.2∈B ∧ w.1-w.2.1∈C := by
    have h := (mem_sigma.mp hw).2
    obtain ⟨hp,hf⟩ := mem_filter.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    obtain ⟨hb,hc⟩ := mem_filter.mp hu
    obtain ⟨hb',hc'⟩ := mem_filter.mp hv
    exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hb,hc'⟩,by
      change w.2.1+(w.1-w.2.2)∉A
      rwa [show w.2.1+(w.1-w.2.2)=w.1+w.2.1-w.2.2 by ring]⟩,hb',hc⟩
  have hB : D.card≤(F×ˢB).card := by
    apply card_le_card_of_injOn (fun w : (s : ℤ) × (ℤ×ℤ) => ((w.2.1,w.1-w.2.2),w.2.2))
    · intro w hw; exact mem_product.mpr ⟨(parts w hw).1,(parts w hw).2.1⟩
    · rintro ⟨s,u,v⟩ _ ⟨z,x,y⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl,h₁⟩,rfl⟩ := h
      congr 1; omega
  have hC : D.card≤(F×ˢC).card := by
    apply card_le_card_of_injOn (fun w : (s : ℤ) × (ℤ×ℤ) => ((w.2.1,w.1-w.2.2),w.1-w.2.1))
    · intro w hw; exact mem_product.mpr ⟨(parts w hw).1,(parts w hw).2.2⟩
    · rintro ⟨s,u,v⟩ _ ⟨z,x,y⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl,h₁⟩,h₂⟩ := h
      have hs : s=z := by omega
      have hv : v=y := by omega
      subst z y; rfl
  rw [card_product] at hB hC
  rcases le_total B.card C.card with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

end LTS142.Rectangles
