import EnergyBand
import ProgressionBridge
import Mathlib.Combinatorics.Pigeonhole

namespace LTS142.TwoArc
open Finset

/-- Averaging over every shift and band gives a bound for the official
interval extremal function, including intervals shorter than the modulus. -/
theorem interval_bound {N n m B R : ℕ} (hm : Odd m) (hB : 0<B) (hR : 0<R)
    (hr : B*R=9*m) (hp : B^n=9*m) (hN : N≤9*m) :
    N*5^n ≤ 9^n*(8*n*B^2+1)*Set.IsAPOfLengthFree.maxCard 4 N := by
  classical
  have hmpos : 0<m := by obtain ⟨k,hk⟩ := hm; omega
  let : NeZero (9*m) := ⟨by positivity⟩
  let X := Fin N × (Fin n → Fin (5*m))
  let Y := (Fin n → ZMod (9*m)) × Fin (8*n*B^2+1)
  let color (a : X) : Y := (shift B (a.1.val+1) a.2,
    ⟨band R a.2,band_bounds hm hR hr a.2⟩)
  let r := Set.IsAPOfLengthFree.maxCard 4 N
  have hc : Fintype.card X ≤ Fintype.card Y * r := by
    by_contra! he
    obtain ⟨y,hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card color he
    let F := univ.filter fun a : X => color a=y
    let S := F.image (fun a : X => a.1.val+1)
    have hS : S⊆Icc 1 N := by
      intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact mem_Icc.mpr ⟨by omega,a.1.isLt⟩
    have info (x : ℕ) (hx : x∈S) : ∃ s : Fin n → Fin (5*m),
        shift B x s=y.1 ∧ band R s=y.2.val := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      have hh : color a=y := (mem_filter.mp ha).2
      exact ⟨a.2,congrArg Prod.fst hh,congrArg (fun b : Y => b.2.val) hh⟩
    have hfree : (S:Set ℕ).IsAPOfLengthFree 4 := by
      apply (Erdos142Ambient.official_four_free S).mpr
      intro x d hd h₀ h₁ h₂ h₃
      obtain ⟨s,hs,hs'⟩ := info _ h₀
      obtain ⟨t,ht,ht'⟩ := info _ h₁
      obtain ⟨u,hu,hu'⟩ := info _ h₂
      obtain ⟨v,hv,hv'⟩ := info _ h₃
      have hlast := (mem_Icc.mp (hS h₃)).2
      have hlow := aligned_lower hm hB hr hp x d hd (by omega) s t u v y.1 hs ht hu hv
      exact (band_upper hm hR s t u v hs' ht' hu' hv').not_ge hlow
    have hcard : S.card=F.card := by
      apply card_image_of_injOn
      intro a ha b hb hab
      have hab' : a.1=b.1 := Fin.ext (Nat.add_right_cancel hab)
      have ha' : color a=y := (mem_filter.mp ha).2
      have hb' : color b=y := (mem_filter.mp hb).2
      apply Prod.ext hab'
      apply shift_injective_at hm B (a.1.val+1)
      exact (congrArg Prod.fst ha').trans (by simpa only [hab'] using (congrArg Prod.fst hb').symm)
    have hmax : S.card≤r := by
      let C := {Finset.card T | (T : Finset ℕ) (_ : T⊆Icc 1 N)
        (_ : (T:Set ℕ).IsAPOfLengthFree (4:ℕ))}
      have hmC : S.card∈C := ⟨S,hS,hfree,rfl⟩
      apply le_csSup _ hmC
      refine ⟨(Icc 1 N).card,?_⟩
      rintro k ⟨T,hT,_,rfl⟩
      exact card_le_card hT
    exact (not_lt_of_ge (hcard ▸ hmax)) hy
  have hc' : N*(5*m)^n≤(9*m)^n*(8*n*B^2+1)*r := by
    simpa [X,Y,Fintype.card_fun,ZMod.card] using hc
  apply Nat.le_of_mul_le_mul_right _ (show 0<m^n by positivity)
  simpa only [Nat.mul_pow,mul_assoc,mul_comm,mul_left_comm] using hc'

/-- The integer parameter b selects an odd radix divisible by nine. -/
theorem radix_interval_bound (N b d : ℕ) (h : N≤(18*b+9)^(d+1)) :
    N*5^(d+1) ≤ 9^(d+1)*(8*(d+1)*(18*b+9)^2+1)*Set.IsAPOfLengthFree.maxCard 4 N := by
  let B := 18*b+9
  let R := B^d
  let m := (2*b+1)*R
  have hB : Odd B := ⟨9*b+4,by dsimp [B]; omega⟩
  have hR : Odd R := hB.pow
  have hm : Odd m := (show Odd (2*b+1) from ⟨b,rfl⟩).mul hR
  have hr : B*R=9*m := by dsimp [m,B]; ring
  have hp : B^(d+1)=9*m := by rw [pow_succ',← hr]
  have hpB : 0<B := by dsimp [B]; omega
  have hpR : 0<R := pow_pos hpB _
  exact interval_bound hm hpB hpR hr hp (hp ▸ h)

end LTS142.TwoArc
