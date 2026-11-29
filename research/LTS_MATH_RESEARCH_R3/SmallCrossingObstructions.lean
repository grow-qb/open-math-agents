import SaturatedPackingCost
namespace LTS142.Crossings
open Finset LTS142.Gap LTS142.Rulers

def fails (k : ℕ) (A : Finset ℕ) : Bool :=
  decide (∃ a∈A, ∃ b∈A, a<b ∧ ∀ i∈range k, a+i*(b-a)∈A)

theorem fails_iff {k : ℕ} (hk : 2≤k) {A : Finset ℕ} : fails k A=true ↔ ¬(A:Set ℕ).IsAPOfLengthFree k := by
  rw [contains_edge hk]
  simp only [fails,decide_eq_true_eq,mem_range]
  constructor
  · rintro ⟨a,ha,b,hb,lt,all⟩
    refine ⟨a,b-a,by omega,?_⟩; intro x hx; obtain ⟨i,hi,rfl⟩:=mem_image.mp hx; exact all i (mem_range.mp hi)
  rintro ⟨a,d,hd,sub⟩
  have all (i : ℕ) (hi : i<k) : a+i*d∈A := sub (mem_image_of_mem _ (mem_range.mpr hi))
  exact ⟨a,by simpa using all 0 (by omega),a+d,by simpa using all 1 (by omega),by omega,by simpa using all⟩

theorem certified_upper {k N K : ℕ} (hk : 2≤k) (hn : 0<N)
    (check : ∀ S∈(Icc 1 N).powersetCard (K+1), fails k S=true) : extrem k N≤K := by
  obtain ⟨A,sub,free,top,_⟩:=Erdos142Ambient.official_extremizer hn (show 0<k-1 by omega)
  rw [show k-1+1=k by omega] at free top
  by_contra! large
  change A.card=extrem k N at top
  obtain ⟨S,inside,size⟩:=exists_subset_card_eq (show K+1≤A.card by omega)
  have f : (S:Set ℕ).IsAPOfLengthFree k := fun U hu h => free U (hu.trans inside) h
  exact (fails_iff hk).mp (check S (mem_powersetCard.mpr ⟨inside.trans sub,size⟩)) f

theorem certified_lower {k N : ℕ} (hk : 2≤k) (S : Finset ℕ) (sub : S⊆Icc 1 N) (test : fails k S=false) :
    S.card≤extrem k N := by
  apply length_cap sub
  by_contra no; have := (fails_iff hk).mpr no; simp_all
end LTS142.Crossings
