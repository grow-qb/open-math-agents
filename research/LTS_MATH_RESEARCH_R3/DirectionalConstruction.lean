import DirectionBudget
import ExtremalShiftLayers
import CyclicGuards

namespace LTS142.Rulers
open Finset

/-- A cyclic four-free set of the exact interval extremal cardinality
in a group only twice as long, allowing independently shifted copies. -/
theorem cyclic_extremizer {N : ℕ} (hn : 0<N) :
    ∃ E : Finset (ZMod (2*N+1)), E.card=Set.IsAPOfLengthFree.maxCard 4 N ∧
      0<E.card ∧ ∀ a d : ZMod (2*N+1), (∀ i : Fin 4, a+(i.val:ZMod (2*N+1))*d∈E) → d=0 := by
  classical
  let Q := 2*N+1
  have : NeZero Q := ⟨by dsimp [Q]; omega⟩
  obtain ⟨A,hA,hF,hpos,hr⟩ := signed_extremizer hn
  let E := A.image (fun x : ℤ => (x:ZMod Q))
  have inj : Set.InjOn (fun x : ℤ => (x:ZMod Q)) A := by
    intro x hx y hy he
    have hx' := mem_Icc.mp (hA hx)
    have hy' := mem_Icc.mp (hA hy)
    have eq := (ZMod.intCast_eq_intCast_iff_dvd_sub x y Q).mp he
    have hQ : (Q:ℤ)=2*N+1 := by simp [Q]
    obtain ⟨k,hk⟩ := eq
    rw [hQ] at hk
    have hp : 0<2*(N:ℤ)+1 := by positivity
    have h1 : k<1 := (mul_lt_mul_iff_right₀ hp).mp (by rw [←hk,mul_one]; omega)
    have h2 : -1<k := (mul_lt_mul_iff_right₀ hp).mp (by rw [←hk,mul_neg_one]; omega)
    rw [show k=0 by omega,mul_zero] at hk; omega
  have hc : E.card=A.card := card_image_of_injOn inj
  refine ⟨E,hc.trans hr,hc ▸ hpos,?_⟩
  intro a d hall
  have hp : 0<(Q:ℤ) := by dsimp [Q]; positivity
  have hQ : 2*((N:ℤ)-0)<Q := by dsimp [Q]; push_cast; omega
  have h := repeat_rigid hp hQ (·∈A) hF (fun _ h => mem_Icc.mp (hA h)) a.val d.val (by
    intro i
    obtain ⟨v,hv,he⟩ := mem_image.mp (hall i)
    refine ⟨v,hv,(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ Q).mp ?_⟩
    push_cast; simpa only [ZMod.natCast_zmod_val] using he)
  simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mpr h

noncomputable def occupiedCount {P : ℕ} (R : Ruler P) : ℕ :=
  ((univ : Finset (Fin P)).filter fun i => (R.color i.val).isSome).card

theorem matching_mass {P T : ℕ} [NeZero P] (R : Ruler P) (hR : CrossBasis R (2*(T:ℤ))) :
    T^2≤occupiedCount R := by
  classical
  obtain ⟨M,step,H⟩ := matching_steps R hR 0 1 1 (by simp)
  let occ := (univ : Finset (Fin P)).filter fun i => (R.color i.val).isSome
  let g (j : Fin T × Fin T) : Fin P := ⟨(M.left j).val,ZMod.val_lt _⟩
  have cast_g (j : Fin T × Fin T) : ((g j).val:ZMod P)=M.left j := ZMod.natCast_zmod_val _
  have member (j : Fin T × Fin T) : g j∈occ := by
    obtain ⟨_,_,ha,_,hl,_⟩ := H j
    have hc : R.color ((g j).val:ℤ)=R.color (0+(step j:ℤ)*1) := by
      apply color_congr; simpa only [Int.cast_natCast] using (cast_g j).trans ha.symm
    exact mem_filter.mpr ⟨mem_univ _,hc ▸ hl⟩
  let F (j : Fin T × Fin T) : ↑occ := ⟨g j,member j⟩
  have inj : Function.Injective F := by
    intro i j he; apply M.left_inj
    rw [←cast_g,←cast_g]; exact congrArg (fun w : ↑occ => (w.val.val:ZMod P)) he
  simpa only [pow_two,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,occupiedCount,occ] using
    Fintype.card_le_of_injective F inj

/-- Finite simultaneous affine-window obstruction controlled solely by the
cardinality of the input. P is the maximum trial length, not the group size. -/
theorem directional_lift {Q : ℕ} [NeZero Q] (E : Finset (ZMod Q)) (ha : 0<E.card)
    (hF : ∀ a d : ZMod Q, (∀ i : Fin 4, a+(i.val:ZMod Q)*d∈E) → d=0) :
    let T := trialSide Q E.card
    ∃ (P : ℕ) (R : Ruler P) (f : ZMod P → ZMod Q), 0<P ∧ P≤(2*T)^2*squareOverhead (2*T) ∧
      T^2≤occupiedCount R ∧
      (∀ x d : ℤ, (∀ i : Fin 4, shifted R E f (x+(i.val:ℤ)*d)) → (P:ℤ)*Q∣d) ∧
      ∀ x s : Fin (P*Q), IsUnit (s.val:ZMod P) → ∃ h : ℕ, 0<h ∧ h<P ∧
        shifted R E f ((x.val:ℤ)+(h:ℤ)*s.val) ∧ shifted R E f ((x.val:ℤ)-(h:ℤ)*s.val) := by
  classical
  let T := trialSide Q E.card
  have ht : 0<2*T := by dsimp [T,trialSide]; positivity
  obtain ⟨P,R,hp,hsize,hR⟩ := near_square_cross_palette ht
  have : NeZero P := ⟨hp.ne'⟩
  have hR' : CrossBasis R (2*(T:ℤ)) := by simpa using hR
  have hq := Nat.pos_of_ne_zero (NeZero.ne Q)
  have he : E.card≤Q := (Finset.card_le_univ _).trans_eq (ZMod.card Q)
  obtain ⟨f,h⟩ := simultaneous_directions R hR' E (affordable_trials hq ha he hsize)
  exact ⟨P,R,f,hp,hsize,matching_mass R hR',shifted_rigid hp R E hF f,h⟩

end LTS142.Rulers
