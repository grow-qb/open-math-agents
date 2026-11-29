import ColorMatching

namespace LTS142.Rulers
open Finset

/-- Each occupied low residue independently translates the same high set. -/
def shifted {P Q : ℕ} (R : Ruler P) (E : Finset (ZMod Q)) (f : ZMod P → ZMod Q)
    (x : ℤ) : Prop :=
  (R.color x).isSome ∧ (((x/(P:ℤ):ℤ):ZMod Q)-f (x:ZMod P))∈E

theorem shifted_periodic {P Q : ℕ} (hp : 0<P) (R : Ruler P) (E : Finset (ZMod Q))
    (f : ZMod P → ZMod Q) (x u : ℤ) :
    shifted R E f (x+(P:ℤ)*Q*u) ↔ shifted R E f x := by
  have hp' : (P:ℤ)≠0 := by exact_mod_cast hp.ne'
  unfold shifted
  rw [mul_assoc,R.periodic,Int.add_mul_ediv_left _ _ hp']
  push_cast
  simp

/-- A four-progression in the repeated set forces a zero modular step,
for every choice of the shifts. -/
theorem shifted_rigid {P Q : ℕ} (hp : 0<P) (R : Ruler P) (E : Finset (ZMod Q))
    (hE : ∀ a d : ZMod Q, (∀ i : Fin 4, a+(i.val:ZMod Q)*d∈E) → d=0)
    (f : ZMod P → ZMod Q) (x d : ℤ) (hall : ∀ i : Fin 4, shifted R E f (x+(i.val:ℤ)*d)) :
    (P:ℤ)*Q∣d := by
  have hp' : (0:ℤ)<P := by exact_mod_cast hp
  obtain ⟨e,he⟩ := R.rigid x d fun i => (hall i).1
  have hq : (e:ZMod Q)=0 := by
    apply hE (((x/(P:ℤ):ℤ):ZMod Q)-f (x:ZMod P)) e
    intro i
    have used := (hall i).2
    rw [he,divide_step hp'] at used
    push_cast at used
    simp only [ZMod.natCast_self,zero_mul,mul_zero,add_zero] at used
    convert used using 1; ring
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd e Q).mp hq
  exact ⟨u,by rw [he,hu]; ring⟩

theorem good_pair_card {Q : ℕ} [NeZero Q] (E : Finset (ZMod Q)) (a b : ZMod Q) :
    Fintype.card {v : ZMod Q × ZMod Q // a-v.1∈E ∧ b-v.2∈E}=E.card^2 := by
  classical
  let e : {v : ZMod Q × ZMod Q // a-v.1∈E ∧ b-v.2∈E} ≃ (↑E × ↑E) := {
    toFun := fun v => (⟨a-v.val.1,v.property.1⟩,⟨b-v.val.2,v.property.2⟩)
    invFun := fun w => ⟨(a-w.1.val,b-w.2.val),by simp⟩
    left_inv := by intro v; apply Subtype.ext; simp
    right_inv := by intro w; apply Prod.ext <;> apply Subtype.ext <;> simp }
  simpa only [Fintype.card_prod,Fintype.card_coe,pow_two] using Fintype.card_congr e

theorem bad_pair_card {Q : ℕ} [NeZero Q] (E : Finset (ZMod Q)) (a b : ZMod Q) :
    Fintype.card {v : ZMod Q × ZMod Q // ¬(a-v.1∈E ∧ b-v.2∈E)}=Q^2-E.card^2 := by
  rw [Fintype.card_subtype_compl,good_pair_card,Fintype.card_prod,ZMod.card]; simp only [pow_two]

/-- The conditional fibers have exactly the same size for every low
residue, whatever shifts are used. -/
theorem fiber_size {Q : ℕ} [NeZero Q] (E : Finset (ZMod Q)) (u : ZMod Q) :
    (univ.filter fun z : ZMod Q => z-u∈E).card=E.card := by
  classical
  let e : {z : ZMod Q // z-u∈E} ≃ ↑E := {
    toFun := fun z => ⟨_,z.property⟩
    invFun := fun v => ⟨v.val+u,by simp⟩
    left_inv := by intro z; apply Subtype.ext; simp
    right_inv := by intro v; apply Subtype.ext; simp }
  have h := Fintype.card_congr e
  rw [Fintype.card_coe] at h
  simpa only [Fintype.card_subtype] using h

end LTS142.Rulers
