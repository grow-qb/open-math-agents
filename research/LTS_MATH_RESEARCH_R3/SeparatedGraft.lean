import ExtremalRadiusLaw
import OfficialRoth

namespace LTS142.Gap
open Finset

noncomputable abbrev extrem := Set.IsAPOfLengthFree.maxCard

/-- An arbitrarily wide k-free set can follow a short (k+1)-free prefix:
a mixed progression with only its first point in the prefix would leave
k consecutive old points in the suffix. Two prefix points bound its step. -/
theorem graft_free {L k : ℕ} (hk : 2≤k) {A B : Finset ℕ} (hA : A⊆Icc 1 L)
    (hB : ∀ x∈B, 0<x) (fa : (A:Set ℕ).IsAPOfLengthFree (k+1:ℕ))
    (fb : (B:Set ℕ).IsAPOfLengthFree (k:ℕ)) :
    ((A ∪ B.image (fun x => 2*L+x) : Finset ℕ):Set ℕ).IsAPOfLengthFree (k+1:ℕ) := by
  classical
  apply (Erdos142Ambient.official_free_iff _ _ (by omega)).mpr
  intro a d hd hall
  let high := B.image (fun x => 2*L+x)
  have lift {v : ℕ} (h : v∈high) : 2*L<v ∧ v-2*L∈B := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ⟨by have := hB x hx; omega,by simpa using hx⟩
  have split (i : ℕ) (hi : i<k+1) : a+i*d∈A ∨ a+i*d∈high := mem_union.mp (hall i hi)
  by_cases hs : a+d≤L
  · have recover {v : ℕ} (h : v∈A ∨ v∈high) (hl : v≤2*L) : v∈A := by
      rcases h with h|h
      · exact h
      · have := (lift h).1; omega
    apply (Erdos142Ambient.official_free_iff _ _ (by omega)).mp fa a d hd
    intro i hi
    induction i with
    | zero => exact recover (split 0 (by omega)) (by simp; omega)
    | succ i ih =>
      have hl := (mem_Icc.mp (hA (ih (by omega)))).2
      apply recover (split (i+1) hi)
      rw [Nat.add_mul,one_mul]; omega
  · have get (i : ℕ) (hi : i<k) : 2*L<a+(i+1)*d ∧ a+(i+1)*d-2*L∈B := by
      rcases split (i+1) (by omega) with h|h
      · have hh := (mem_Icc.mp (hA h)).2
        rw [Nat.add_mul,one_mul] at hh; omega
      · exact lift h
    have base := (get 0 (by omega)).1
    simp only [Nat.zero_add,one_mul] at base
    apply (Erdos142Ambient.official_free_iff _ _ hk).mp fb (a+d-2*L) d hd
    intro i hi
    have h := (get i hi).2
    rw [Nat.add_mul,one_mul] at h
    rwa [show a+d-2*L+i*d=a+(i*d+d)-2*L by omega]

theorem larger_from_prefix {L M k : ℕ} (hL : 0<L) (hM : 0<M) (hk : 2≤k) :
    extrem (k+1) L+extrem k M≤extrem (k+1) (2*L+M) := by
  classical
  obtain ⟨A,hA,fa,ha,_⟩ := Erdos142Ambient.official_extremizer hL (show 0<k by omega)
  obtain ⟨B,hB,fb,hb,_⟩ := Erdos142Ambient.official_extremizer hM (show 0<k-1 by omega)
  rw [show k-1+1=k by omega] at fb hb
  let H := B.image (fun x => 2*L+x)
  have sep : Disjoint A H := by
    apply disjoint_left.mpr
    intro z hz ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have := (mem_Icc.mp (hB hx)).1
    have := (mem_Icc.mp (hA hz)).2; omega
  have bound : A∪H⊆Icc 1 (2*L+M) := by
    intro z hz; rcases mem_union.mp hz with h|h
    · obtain ⟨hl,hu⟩ := mem_Icc.mp (hA h); exact mem_Icc.mpr ⟨hl,by omega⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨hl,hu⟩ := mem_Icc.mp (hB hx)
      exact mem_Icc.mpr ⟨by omega,by omega⟩
  have f := graft_free hk hA (fun x hx => (mem_Icc.mp (hB hx)).1) fa fb
  have cap := LTS142.Rulers.length_cap bound f
  have size : H.card=B.card := card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  rwa [card_union_of_disjoint sep,ha,size,hb] at cap

end LTS142.Gap
