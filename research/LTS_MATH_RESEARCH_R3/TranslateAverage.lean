import TranslateHazards

namespace LTS142.Planting
open Finset

def damaged (k : ℕ) (A P : Finset ℕ) (t : ℕ) := A.filter (fun x => ((t:ℤ),x)∈hits (k:=k) A P)
def clean (k : ℕ) (A P : Finset ℕ) (t : ℕ) := A\damaged k A P t

theorem clean_iff {k t x : ℕ} {A P : Finset ℕ} :
    x∈clean k A P t ↔ x∈A ∧ ((t:ℤ),x)∉hits (k:=k) A P := by
  simp [clean,damaged]; tauto

theorem clean_card (k t : ℕ) (A P : Finset ℕ) : (clean k A P t).card+(damaged k A P t).card=A.card :=
  card_sdiff_add_card_eq_card (filter_subset _ _)

theorem damage_total (k W : ℕ) (A P : Finset ℕ) :
    (∑ t∈range W, (damaged k A P t).card)≤A.card*P.card*(1+k^3*(A.card+P.card)) := by
  classical
  let S := (range W).sigma (fun t => damaged k A P t)
  have bound : S.card≤(hits (k:=k) A P).card := by
    apply card_le_card_of_injOn (fun (q : Σ _ : ℕ, ℕ) => ((q.1:ℤ),q.2))
    · intro q h; exact (mem_filter.mp (mem_sigma.mp h).2).2
    · rintro ⟨i,x⟩ _ ⟨j,y⟩ _ eq
      have h := Prod.mk.inj eq; dsimp at h
      have ij : i=j := by exact_mod_cast h.1
      obtain rfl := ij; obtain rfl := h.2; rfl
  exact (show (∑ t∈range W, (damaged k A P t).card)=S.card by simp [S,card_sigma]).le.trans
    (bound.trans (hits_bound k A P))

theorem low_damage_shift (k : ℕ) {W : ℕ} (hw : 0<W) (A P : Finset ℕ) :
    ∃ t<W, W*(A.card-(clean k A P t).card)≤A.card*P.card*(1+k^3*(A.card+P.card)) := by
  classical
  obtain ⟨t,ht,small⟩ := exists_min_image (range W) (fun t => (damaged k A P t).card) ⟨0,mem_range.mpr hw⟩
  have b := sum_le_sum (s:=range W) (f:=fun _ => (damaged k A P t).card) small
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at b
  have e := clean_card k t A P
  refine ⟨t,mem_range.mp ht,?_⟩; rw [show A.card-(clean k A P t).card=(damaged k A P t).card by omega]
  exact b.trans (damage_total k W A P)

theorem clean_disjoint {k t : ℕ} (A P : Finset ℕ) : Disjoint (clean k A P t) (P.image (fun x => t+x)) := by
  apply disjoint_left.mpr; intro x hx hi
  obtain ⟨c,hc,eq⟩ := mem_image.mp hi
  obtain ⟨ha,hn⟩ := clean_iff.mp hx
  exact hn (hit_same ha hc eq.symm)

theorem third_index {k : ℕ} (hk : 3≤k) (i j : Fin k) : ∃ u : Fin k, u≠i ∧ u≠j := by
  classical
  let D : Finset (Fin k) := {i,j}
  have b : D.card≤2 := by
    apply (card_insert_le _ _).trans; simp
  have ex : Dᶜ.Nonempty := by apply card_pos.mp; rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨u,hu⟩ := ex; exact ⟨u,by simpa [D,not_or] using mem_compl.mp hu⟩

end LTS142.Planting
