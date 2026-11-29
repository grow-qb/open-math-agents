import PaddedProbe
import Mathlib.Algebra.Field.ZMod

namespace LTS142.DigitCeiling
open Finset

def isRow {k p : ℕ} (D Z : Finset (ZMod p)) (v : Fin k → ↑D) :=
  ∃ a d : ZMod p, d∉Z ∧ ∀ i, (v i).val=a+(i.val:ZMod p)*d

/-- For a dense alphabet, probing nonforbidden directions strictly reduces
the linear discrepancy in the direction of its worst negative cell. -/
theorem affine_score {k p : ℕ} [Fact p.Prime] (hk : 0<k) (hkp : k≤p)
    (D Z : Finset (ZMod p)) (F : Fin k → ↑D → ℤ) (hf : Centered F)
    {M : ℤ} (hM : 0<M) (low : ∀ i x, -M≤F i x) (witness : ∃ i x, F i x= -M)
    (room : (k:ℤ)*(Z.card:ℤ)+((k:ℤ)-1)^2*(Dᶜ.card:ℤ)<(p:ℤ)) :
    ∃ v, isRow D Z v ∧ (p:ℤ)*score F v≤ -M := by
  classical
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨j,x,hx⟩ := witness
  let u (i : Fin k) : ZMod p := (i.val:ZMod p)-(j.val:ZMod p)
  let probe (d : ZMod p) (i : Fin k) := x.val+u i*d
  have bij (i : Fin k) (hi : i≠j) : Function.Bijective (fun d => probe d i) := by
    have non : u i≠0 := by
      intro he
      have eq := sub_eq_zero.mp he
      have e := congrArg ZMod.val eq
      rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hkp),ZMod.val_natCast_of_lt (j.isLt.trans_le hkp)] at e
      exact hi (Fin.ext e)
    exact ((Equiv.addLeft x.val).bijective.comp (Equiv.mulLeft₀ (u i) non).bijective)
  obtain ⟨d,v,hd,hv,hs⟩ := probe_score D Z F hf hM low j x hx probe (by simp [probe,u]) bij
    (by simpa only [Fintype.card_fin,ZMod.card] using room)
  refine ⟨v,⟨x.val-(j.val:ZMod p)*d,d,hd,?_⟩,by simpa only [ZMod.card] using hs⟩
  intro i; rw [hv]; dsimp [probe,u]; ring

/-- A whole array of nonforbidden arithmetic progressions with exactly
uniform digit frequencies separately in every role. No constant rows are
needed if the forbidden steps contain zero. -/
theorem balanced_directions {k p : ℕ} [Fact p.Prime] (hk : 0<k) (hkp : k≤p)
    (D Z : Finset (ZMod p)) (hD : 1<D.card)
    (room : (k:ℤ)*(Z.card:ℤ)+((k:ℤ)-1)^2*(Dᶜ.card:ℤ)<(p:ℤ)) :
    ∃ (n : ℕ) (v : ℕ → Fin k → ↑D), 0<n ∧ (∀ j<n, isRow D Z (v j)) ∧
      ∀ i x, D.card*((range n).filter (fun j => v j i=x)).card=n := by
  classical
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hD
  let ax : ↑D := ⟨a,ha⟩
  let bx : ↑D := ⟨b,hb⟩
  have different : ax≠bx := fun e => hab (congrArg Subtype.val e)
  let : Nonempty (↑D) := ⟨ax⟩
  let F (_ : Fin k) (z : ↑D) : ℤ := (if z=bx then 1 else 0)-(if z=ax then 1 else 0)
  have ht : Centered F := by intro i; simp [F,sum_sub_distrib]
  have exist := affine_score hk hkp D Z F ht (M:=1) (by decide) (by
    intro i x; dsimp [F]; split <;> split <;> omega)
    ⟨⟨0,hk⟩,ax,by simp [F,different]⟩ room
  obtain ⟨row,hr,_⟩ := exist
  have result := balance_from_score (isRow (k:=k) D Z) p (Fact.out : p.Prime).pos ⟨row,hr⟩
    (fun T hT M hm lo w => affine_score hk hkp D Z T hT hm lo w room)
  simpa only [Fintype.card_coe] using result

end LTS142.DigitCeiling
