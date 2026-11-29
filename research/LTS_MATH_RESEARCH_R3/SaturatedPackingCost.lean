import TwoBlockCover
namespace LTS142.Crossings
open Finset LTS142.Gap LTS142.Rulers

noncomputable def packNumber (k : ℕ) (S : Finset ℕ) : ℕ := by
  classical
  exact ((S.powerset.powerset).filter (packing k S)).sup Finset.card

theorem pack_lower {k : ℕ} {S : Finset ℕ} {F : Finset (Finset ℕ)} (h : packing k S F) :
    F.card≤packNumber k S := by
  classical
  apply Finset.le_sup (f:=Finset.card); apply mem_filter.mpr
  exact ⟨mem_powerset.mpr (fun e he => mem_powerset.mpr (h.1 e he).1),h⟩

theorem pack_upper {k : ℕ} (hk : 2≤k) {S A : Finset ℕ} (inc : A⊆S) (free : (A:Set ℕ).IsAPOfLengthFree k) :
    packNumber k S≤S.card-A.card := by
  classical
  unfold packNumber; apply Finset.sup_le; intro F h; exact packing_hits hk inc free (mem_filter.mp h).2

noncomputable def localPenalty (k M : ℕ) (S : Finset ℕ) := 2*extrem k M-S.card
noncomputable def mixedCost (k M : ℕ) (S : Finset ℕ) := localPenalty k M S+packNumber k S
noncomputable def blockDeficit (k M : ℕ) := 2*extrem k M-extrem k (2*M)

theorem deficit_le_cost {k M : ℕ} (hk : 2≤k) {S : Finset ℕ} (ok : localFree k M S) :
    blockDeficit k M≤k*mixedCost k M S := by
  obtain ⟨F,pack,le⟩:=packing_bound hk S ok.1
  have up := pack_lower pack
  have mx := le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left k up) _)
  have cap := local_cap hk ok
  have d : localPenalty k M S+S.card=2*extrem k M := Nat.sub_add_cancel cap
  have p := Nat.le_mul_of_pos_left (localPenalty k M S) (show 0<k by omega)
  unfold blockDeficit mixedCost; rw [Nat.mul_add]; omega

theorem cost_witness {k M : ℕ} (hk : 2≤k) (hm : 0<M) :
    ∃ S : Finset ℕ, fullLocal k M S ∧ mixedCost k M S≤blockDeficit k M := by
  obtain ⟨A,sub,free,top,_⟩:=Erdos142Ambient.official_extremizer (N:=2*M) (by positivity) (show 0<k-1 by omega)
  rw [show k-1+1=k by omega] at free top
  obtain ⟨S,inside,full⟩:=saturated_extension (local_from_free sub free)
  have bnd:=pack_upper hk inside free
  have cap:=local_cap hk full.1
  have order:=card_le_card inside
  change A.card=extrem k (2*M) at top
  refine ⟨S,full,?_⟩; unfold mixedCost localPenalty blockDeficit; omega

noncomputable def cheapest (k M : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset ℕ, fullLocal k M S ∧ mixedCost k M S=n}

theorem cheapest_bounds {k M : ℕ} (hk : 2≤k) (hm : 0<M) :
    cheapest k M≤blockDeficit k M ∧ blockDeficit k M≤k*cheapest k M := by
  obtain ⟨S,full,bound⟩ := cost_witness hk hm
  let V := {n : ℕ | ∃ U : Finset ℕ, fullLocal k M U ∧ mixedCost k M U=n}
  have item : mixedCost k M S∈V := ⟨S,full,rfl⟩
  have reach : sInf V ∈V := Nat.sInf_mem ⟨_,item⟩
  obtain ⟨U,hu,equal⟩:=reach
  change sInf V≤_ ∧ _≤k*sInf V
  exact ⟨(Nat.sInf_le item).trans bound,equal ▸ deficit_le_cost hk hu.1⟩
end LTS142.Crossings
