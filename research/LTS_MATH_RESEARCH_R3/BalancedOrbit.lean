import BalancedDirections

namespace LTS142.DigitCeiling
open Finset

def slice {p : ℕ} (D : Finset (ZMod p)) (n : ℕ) : Set (Fin n → ZMod p) :=
  {v | (∀ c, v c∈D) ∧ ∀ a∈D, LTS142.Exceptional.count v a=n/D.card}

theorem count_fin_range (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((univ:Finset (Fin n)).filter (fun c => P c.val)).card=((range n).filter P).card := by
  apply card_bij (fun c _ => c.val)
  · intro c hc; exact mem_filter.mpr ⟨mem_range.mpr c.isLt,(mem_filter.mp hc).2⟩
  · intro c _ e _ h; exact Fin.ext h
  · intro c hc; obtain ⟨hr,hp⟩ := mem_filter.mp hc
    exact ⟨⟨c,mem_range.mp hr⟩,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩

/-- Transfer a genuine array into the official set-of-progressions predicate,
including k distinct points and a nonzero vector step. -/
theorem vector_obstruction {p n k : ℕ} [Fact p.Prime] (hk : 2≤k) (hkp : k≤p)
    (a d : Fin n → ZMod p) (hn : ∃ c, d c≠0) (S : Set (Fin n → ZMod p))
    (inside : ∀ i : Fin k, a+i.val • d∈S) : ¬S.IsAPOfLengthFree k := by
  classical
  let f (i : Fin k) := a+i.val • d
  obtain ⟨c,hc⟩ := hn
  have inj : Function.Injective f := by
    intro i j he
    have e := congrFun he c
    change a c+i.val • d c=a c+j.val • d c at e
    simp only [nsmul_eq_mul,add_right_inj] at e
    have eq := congrArg ZMod.val (mul_right_cancel₀ hc e)
    rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hkp),ZMod.val_natCast_of_lt (j.isLt.trans_le hkp)] at eq
    exact Fin.ext eq
  let P := univ.image f
  have card : P.card=k := by simp [P,card_image_of_injective _ inj]
  intro hf
  have h := hf (P:Set (Fin n → ZMod p)) (by
    intro y hy; obtain ⟨i,_,rfl⟩ := mem_image.mp hy; exact inside i) (by
    refine ⟨a,d,?_,?_⟩
    · simp [card]
    · ext y
      constructor
      · intro hy; obtain ⟨i,_,rfl⟩ := mem_image.mp hy
        exact ⟨i.val,by exact_mod_cast i.isLt,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        exact mem_image.mpr ⟨⟨i,by exact_mod_cast hi⟩,mem_univ _,rfl⟩)
  have small : k≤1 := by exact_mod_cast h
  omega

/-- An explicit density ceiling for the full balanced-composition method.
A nontrivial progression can use an allowed nonzero direction on every
coordinate, with exactly uniform marginals at each of the k positions. -/
theorem uniform_obstruction {k p : ℕ} [Fact p.Prime] (hk : 2≤k) (hkp : k≤p)
    (D Z : Finset (ZMod p)) (hD : 1<D.card) (hz : 0∈Z)
    (room : (k:ℤ)*(Z.card:ℤ)+((k:ℤ)-1)^2*(Dᶜ.card:ℤ)<(p:ℤ)) :
    ∃ n : ℕ, 0<n ∧ D.card∣n ∧ ¬(slice D n).IsAPOfLengthFree k := by
  classical
  obtain ⟨n,v,hn,rows,balanced⟩ := balanced_directions (by omega) hkp D Z hD room
  let a (c : Fin n) := (rows c.val c.isLt).choose
  let d (c : Fin n) := (rows c.val c.isLt).choose_spec.choose
  have cols (c : Fin n) := (rows c.val c.isLt).choose_spec.choose_spec
  have hpos : 0<D.card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp hpos
  have m := balanced (⟨0,by omega⟩:Fin k) ⟨x,hx⟩
  refine ⟨n,hn,⟨_,m.symm⟩,vector_obstruction hk hkp a d ⟨⟨0,hn⟩,?_⟩ _ ?_⟩
  · intro h; apply (cols ⟨0,hn⟩).1; change d ⟨0,hn⟩∈Z; rwa [h]
  · intro i
    have ev (c : Fin n) : (a+i.val • d) c=(v c.val i).val := by
      change a c+i.val • d c=_
      rw [nsmul_eq_mul]; exact ((cols c).2 i).symm
    refine ⟨fun c => ev c ▸ (v c.val i).property,?_⟩
    intro b hb
    let z : ↑D := ⟨b,hb⟩
    have eq (c : Fin n) : (a+i.val • d) c=b ↔ v c.val i=z := by
      rw [ev]; exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    have cnt : LTS142.Exceptional.count (a+i.val • d) b=
        ((range n).filter (fun j => v j i=z)).card := by
      unfold LTS142.Exceptional.count
      simp_rw [eq]; exact count_fin_range n (fun j => v j i=z)
    rw [cnt]
    exact (Nat.mul_div_cancel_left _ hpos).symm.trans (congrArg (fun m => m/D.card) (balanced i z))

end LTS142.DigitCeiling
