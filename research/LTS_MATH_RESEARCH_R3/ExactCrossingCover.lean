import SaturatedPackingCost
namespace LTS142.Crossings
open Finset LTS142.Gap LTS142.Rulers

noncomputable def deletionNumber (k : ℕ) (S : Finset ℕ) : ℕ :=
  sInf {n : ℕ | ∃ A⊆S, (A:Set ℕ).IsAPOfLengthFree k ∧ S.card-A.card=n}

theorem deletion_attained {k : ℕ} (hk : 2≤k) (S : Finset ℕ) :
    ∃ A⊆S, (A:Set ℕ).IsAPOfLengthFree k ∧ S.card-A.card=deletionNumber k S := by
  let V := {n : ℕ | ∃ A⊆S, (A:Set ℕ).IsAPOfLengthFree k ∧ S.card-A.card=n}
  have f : ((∅:Finset ℕ):Set ℕ).IsAPOfLengthFree k := by
    apply (Erdos142Ambient.official_free_iff _ _ hk).mpr
    intro a d hd all; simpa using all 0 (by omega)
  exact Nat.sInf_mem (show V.Nonempty from ⟨_,∅,empty_subset _,f,rfl⟩)

theorem deficit_le_deletion {k M : ℕ} (hk : 2≤k) {S : Finset ℕ} (ok : localFree k M S) :
    blockDeficit k M≤localPenalty k M S+deletionNumber k S := by
  obtain ⟨A,inc,free,loss⟩:=deletion_attained hk S
  have cap := length_cap (inc.trans ok.1) free
  change A.card≤extrem k (2*M) at cap
  have localcap:=local_cap hk ok; have a:=card_le_card inc
  unfold localPenalty blockDeficit; omega

theorem optimal_deletion {k M : ℕ} (hk : 2≤k) (hm : 0<M) :
    ∃ S : Finset ℕ, fullLocal k M S ∧ localPenalty k M S+deletionNumber k S=blockDeficit k M := by
  obtain ⟨A,sub,free,top,_⟩:=Erdos142Ambient.official_extremizer (N:=2*M) (by positivity) (show 0<k-1 by omega)
  rw [show k-1+1=k by omega] at free top
  obtain ⟨S,inc,full⟩:=saturated_extension (local_from_free sub free)
  have hit : deletionNumber k S≤S.card-A.card :=
    Nat.sInf_le (s:={n : ℕ | ∃ T⊆S, (T:Set ℕ).IsAPOfLengthFree k ∧ S.card-T.card=n}) (show S.card-A.card∈_ from ⟨A,inc,free,rfl⟩)
  have lb := deficit_le_deletion hk full.1
  have ub:=local_cap hk full.1; have sizes:=card_le_card inc
  change A.card=extrem k (2*M) at top
  refine ⟨S,full,le_antisymm ?_ lb⟩; unfold localPenalty blockDeficit; omega
end LTS142.Crossings
