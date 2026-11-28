import ThreeLayerBands
import ProgressionBridge
import Mathlib.Combinatorics.Pigeonhole

namespace LTS142.ThreeLayer
open Finset

/-- A lower bound for the pinned three-term interval extremal function,
using the full finite rectangle count in every coordinate pair. -/
theorem interval_bound {N n R B U : ℕ} (hR : 0<R) (hB : 0<B) (hU : 0<U)
    (hr : B*U=6144*R) (hp : B^(n+n)=6144*R) (hN : 8*N≤6144*R) :
    N*460033^n ≤ 1572864^n*(120795955328*n*B^2+1)*Set.IsAPOfLengthFree.maxCard 3 N := by
  classical
  let : NeZero (6144*R) := ⟨by positivity⟩
  let X := Fin N × (Fin n → Symbol R)
  let Y := (Fin n → ZMod (6144*R) × ZMod (6144*R)) × Fin (120795955328*n*B^2+1)
  let color (a : X) : Y := (shift B (a.1.val+1) a.2,
    ⟨band U a.2,band_bound hR hU hr a.2⟩)
  let r := Set.IsAPOfLengthFree.maxCard 3 N
  have hc : Fintype.card X ≤ Fintype.card Y * r := by
    by_contra! he
    obtain ⟨y,hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card color he
    let F := univ.filter fun a : X => color a=y
    let S := F.image (fun a : X => a.1.val+1)
    have hS : S⊆Icc 1 N := by
      intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact mem_Icc.mpr ⟨by omega,a.1.isLt⟩
    have info (x : ℕ) (hx : x∈S) : ∃ s : Fin n → Symbol R,
        shift B x s=y.1 ∧ band U s=y.2.val := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      have hh : color a=y := (mem_filter.mp ha).2
      exact ⟨a.2,congrArg Prod.fst hh,congrArg (fun b : Y => b.2.val) hh⟩
    have hfree : (S:Set ℕ).IsAPOfLengthFree (3:ℕ) := by
      apply (Erdos142Ambient.official_free_iff _ 3 (by decide)).mpr
      intro x d hd hall
      have h₀ : x∈S := by simpa using hall 0 (by decide)
      have h₁ : x+d∈S := by simpa using hall 1 (by decide)
      have h₂ : x+2*d∈S := hall 2 (by decide)
      obtain ⟨s,hs,hs'⟩ := info _ h₀
      obtain ⟨t,ht,ht'⟩ := info _ h₁
      obtain ⟨u,hu,hu'⟩ := info _ h₂
      have hlast := (mem_Icc.mp (hS h₂)).2
      have hlow := aligned_energy hR hB hr hp x d hd (by omega) s t u y.1 hs ht hu
      exact (same_band hR hU s t u hs' ht' hu').not_ge hlow
    have hcard : S.card=F.card := by
      apply card_image_of_injOn
      intro a ha b hb hab
      have hab' : a.1=b.1 := Fin.ext (Nat.add_right_cancel hab)
      have ha' : color a=y := (mem_filter.mp ha).2
      have hb' : color b=y := (mem_filter.mp hb).2
      apply Prod.ext hab'
      apply shift_injective hR B (a.1.val+1)
      exact (congrArg Prod.fst ha').trans (by simpa only [hab'] using (congrArg Prod.fst hb').symm)
    have hmax : S.card≤r := by
      let C := {Finset.card T | (T : Finset ℕ) (_ : T⊆Icc 1 N)
        (_ : (T:Set ℕ).IsAPOfLengthFree (3:ℕ))}
      have hmC : S.card∈C := ⟨S,hS,hfree,rfl⟩
      apply le_csSup _ hmC
      refine ⟨(Icc 1 N).card,?_⟩
      rintro k ⟨T,hT,_,rfl⟩
      exact card_le_card hT
    exact (not_lt_of_ge (hcard ▸ hmax)) hy
  have hc' : N*(4*R^2*2760198)^n≤((6144*R)*(6144*R))^n*(120795955328*n*B^2+1)*r := by
    simpa only [X,Y,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,alphabet_card] using hc
  rw [show 4*R^2*2760198=460033*(24*R^2) by ring,
      show 6144*R*(6144*R)=1572864*(24*R^2) by ring] at hc'
  apply Nat.le_of_mul_le_mul_right _ (show 0<(24*R^2)^n by positivity)
  simpa only [Nat.mul_pow,mul_assoc,mul_comm,mul_left_comm] using hc'

theorem radix_interval_bound (N b d : ℕ) (h : 8*N≤(6144*(b+1))^((d+1)+(d+1))) :
    N*460033^(d+1)≤1572864^(d+1)*(120795955328*(d+1)*(6144*(b+1))^2+1)*
      Set.IsAPOfLengthFree.maxCard 3 N := by
  let B := 6144*(b+1)
  let U := B^(d+d+1)
  let R := (b+1)*U
  have hB : 0<B := by dsimp [B]; positivity
  have hU : 0<U := pow_pos hB _
  have hR : 0<R := Nat.mul_pos (by omega) hU
  have hr : B*U=6144*R := by dsimp only [B,R]; ring
  have hp : B^((d+1)+(d+1))=6144*R := by
    rw [show (d+1)+(d+1)=(d+d+1)+1 by omega,pow_succ',← hr]
  exact interval_bound hR hB hU hr hp (hp ▸ h)

end LTS142.ThreeLayer
