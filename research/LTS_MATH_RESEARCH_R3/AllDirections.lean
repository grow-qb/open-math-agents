import ShiftedFibers

namespace LTS142.Rulers
open Finset LTS142.Assignment

abbrev Directions (P Q : ℕ) :=
  {w : Fin (P*Q) × Fin (P*Q) // IsUnit (w.2.val : ZMod P)}

/-- A single fiber-shift assignment covers every center and every
direction whose residue is invertible modulo P. The failure condition
is a finite integer inequality, including all endpoint correlations. -/
theorem simultaneous_directions {P Q T : ℕ} [NeZero P] [NeZero Q] (R : Ruler P)
    (hR : CrossBasis R (2*(T:ℤ))) (E : Finset (ZMod Q))
    (hsmall : (P*Q)^2*(Q^2-E.card^2)^(T^2)<(Q^2)^(T^2)) :
    ∃ f : ZMod P → ZMod Q, ∀ x s : Fin (P*Q), IsUnit (s.val:ZMod P) →
      ∃ h : ℕ, 0<h ∧ h<P ∧
        shifted R E f ((x.val:ℤ)+(h:ℤ)*s.val) ∧ shifted R E f ((x.val:ℤ)-(h:ℤ)*s.val) := by
  classical
  let W := Directions P Q
  let J := Fin T × Fin T
  let X (w : W) : ℤ := w.val.1.val
  let S (w : W) : ℤ := w.val.2.val
  have build (w : W) := matching_steps R hR (X w) (S w) w.property.unit (by simp [S])
  choose M step hm using build
  let a (w : W) (i : J) : ℤ := X w+(step w i:ℤ)*S w
  let b (w : W) (i : J) : ℤ := X w-(step w i:ℤ)*S w
  let u (w : W) (i : J) : ZMod Q := ((a w i/(P:ℤ):ℤ):ZMod Q)
  let v (w : W) (i : J) : ZMod Q := ((b w i/(P:ℤ):ℤ):ZMod Q)
  let bad (w : W) (i : J) (z : ZMod Q × ZMod Q) := ¬(u w i-z.1∈E ∧ v w i-z.2∈E)
  have hcard : Fintype.card W≤(P*Q)^2 := by
    change Fintype.card {w : Fin (P*Q)×Fin (P*Q) // _}≤_
    simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using
      Fintype.card_le_of_injective (Subtype.val (p:=fun w : Fin (P*Q)×Fin (P*Q) => IsUnit (w.2.val:ZMod P))) Subtype.val_injective
  have h := (Nat.mul_le_mul_right ((Q^2-E.card^2)^(T^2)) hcard).trans_lt hsmall
  have hsize : Fintype.card W*(Q^2-E.card^2)^Fintype.card J <
      (Fintype.card (ZMod Q)*Fintype.card (ZMod Q))^Fintype.card J := by
    simpa only [J,pow_two,Fintype.card_prod,Fintype.card_fin,ZMod.card] using h
  obtain ⟨f,hf⟩ := simultaneous (Q:=ZMod Q) M bad (Q^2-E.card^2)
    (fun w i => (bad_pair_card E (u w i) (v w i)).le) hsize
  refine ⟨f,?_⟩
  intro x s hs
  let w : W := ⟨(x,s),hs⟩
  obtain ⟨i,hi⟩ := hf w
  have good : u w i-f ((M w).left i)∈E ∧ v w i-f ((M w).right i)∈E :=
    Classical.not_not.mp hi
  obtain ⟨hl,hu,ha,hb,h₁,h₂⟩ := hm w i
  refine ⟨step w i,hl,hu,⟨h₁,?_⟩,⟨h₂,?_⟩⟩
  · change u w i-f (a w i:ZMod P)∈E
    rw [show (a w i:ZMod P)=(M w).left i from ha]; exact good.1
  · change v w i-f (b w i:ZMod P)∈E
    rw [show (b w i:ZMod P)=(M w).right i from hb]; exact good.2

/-- Exact mass of the lifted set in a rectangular system of residue
representatives. The probability argument never discards any vertices
from an occupied high fiber. -/
theorem shifted_mass {P Q : ℕ} [NeZero P] [NeZero Q] (R : Ruler P) (E : Finset (ZMod Q))
    (f : ZMod P → ZMod Q) :
    ((univ : Finset (Fin P × ZMod Q)).filter (fun w =>
      (R.color w.1.val).isSome ∧ w.2-f (w.1.val:ZMod P)∈E)).card =
      ((univ : Finset (Fin P)).filter (fun i => (R.color i.val).isSome)).card*E.card := by
  classical
  let S := (univ : Finset (Fin P)).filter fun i => (R.color i.val).isSome
  let F (i : Fin P) := (univ : Finset (ZMod Q)).filter fun z => z-f (i.val:ZMod P)∈E
  let H (i : Fin P) := ({i}:Finset (Fin P))×ˢF i
  have he : (univ.filter (fun w : Fin P × ZMod Q =>
      (R.color w.1.val).isSome ∧ w.2-f (w.1.val:ZMod P)∈E))=S.biUnion H := by
    ext w; rcases w with ⟨i,z⟩; simp [S,H,F]
  have hd : (S:Set (Fin P)).PairwiseDisjoint H := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro w hwi hwj
    have h₁ : w.1=i := mem_singleton.mp (mem_product.mp hwi).1
    have h₂ : w.1=j := mem_singleton.mp (mem_product.mp hwj).1
    exact hij (h₁.symm.trans h₂)
  have hcount (i : Fin P) : (H i).card=E.card := by simp [H,F,fiber_size]
  rw [he,card_biUnion hd]
  simp only [hcount,sum_const,nsmul_eq_mul,Nat.cast_id]
  rfl

end LTS142.Rulers
