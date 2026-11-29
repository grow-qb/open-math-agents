import CrossedDigits
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace LTS142.Rulers
open Finset

noncomputable def rankColor (D : Finset ℤ) (q x : ℤ) : Option ℤ :=
  if h : x%q∈D then some ((D.equivFin ⟨x%q,h⟩).val:ℤ) else none

theorem rank_some (D : Finset ℤ) (q x : ℤ) :
    (rankColor D q x).isSome ↔ x%q∈D := by
  by_cases h : x%q∈D <;> simp [rankColor,h]

noncomputable def ranked {q K : ℤ} (G : Guards q K) (j : ℤ) (D : Finset ℤ)
    (hD : ∀ e∈D, G.layer j e) : Ruler q where
  color := rankColor D q
  periodic x u := by simp [rankColor,Int.add_mul_emod_self_left]
  rigid x d h := by
    apply G.rigid j x d
    intro i
    let z := x+(i.val:ℤ)*d
    have hz := hD (z%q) ((rank_some D q z).mp (h i))
    have hfull := (G.periodic j (z%q) (z/q)).mpr hz
    simpa only [Int.emod_add_mul_ediv] using hfull

theorem rank_available {q K : ℤ} (G : Guards q K) (j : ℤ) (D : Finset ℤ)
    (hD : ∀ e∈D, G.layer j e) (hbox : D⊆Ico 0 q) :
    Available (ranked G j D hD) D.card := by
  intro i hi hi'
  let k : Fin D.card := ⟨i.toNat,by omega⟩
  let e := D.equivFin.symm k
  have he := mem_Ico.mp (hbox e.property)
  refine ⟨e.val,he.1,he.2,?_⟩
  change rankColor D q e.val=some i
  simp only [rankColor,Int.emod_eq_of_lt he.1 he.2,dif_pos e.property]
  have h : D.equivFin e=k := D.equivFin.apply_symm_apply k
  simp only [h,k,Int.toNat_of_nonneg hi]

/-- Averaging over the guard masks supplies many distinct, individually
addressable colors in one cyclically four-free alphabet. -/
theorem largest_guard {q k : ℕ} (hk : 0<k) (G : Guards (q:ℤ) k) :
    ∃ (J : ℕ) (E : Ruler q), q≤k*J ∧ Available E J := by
  classical
  let U := Ico (0:ℤ) q
  let I := Ico (0:ℤ) k
  let D (i : ℤ) := U.filter (G.layer i)
  have hem : I.Nonempty := ⟨0,mem_Ico.mpr ⟨le_rfl,by exact_mod_cast hk⟩⟩
  obtain ⟨j,_,hmax⟩ := I.exists_max_image (fun i => (D i).card) hem
  have cover : U⊆I.biUnion D := by
    intro z hz
    obtain ⟨i,hi,hi',hc⟩ := G.cover z
    exact mem_biUnion.mpr ⟨i,mem_Ico.mpr ⟨hi,hi'⟩,mem_filter.mpr ⟨hz,hc _ (by simp)⟩⟩
  have hc := (card_le_card cover).trans (card_biUnion_le ..)
  have bound := hc.trans (sum_le_sum (s:=I) hmax)
  have hD : ∀ e∈D j, G.layer j e := fun _ h => (mem_filter.mp h).2
  refine ⟨(D j).card,ranked G j (D j) hD,?_,rank_available G j (D j) hD (filter_subset _ _)⟩
  simpa [U,I,Int.card_Ico] using bound

end LTS142.Rulers
