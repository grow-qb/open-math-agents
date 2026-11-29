import ModularSeed
import LocalMidpointBasis

namespace LTS142.Rulers

/-- The color of the low residue selects an entire upper alphabet. -/
def selectRuler {P Q : ℤ} (hp : 0<P) (A : Ruler P) (B : ℤ → Ruler Q) : Ruler (P*Q) where
  color x := (A.color x).bind fun j => (B j).color (x/P)
  periodic x k := by
    rw [mul_assoc,A.periodic,Int.add_mul_ediv_left _ _ hp.ne']
    cases A.color x with
    | none => rfl
    | some j => exact (B j).periodic _ _
  rigid x d hall := by
    have low (i : Fin 4) : (A.color (x+(i.val:ℤ)*d)).isSome := by
      have h := hall i
      cases he : A.color (x+(i.val:ℤ)*d) <;> simp_all
    obtain ⟨e,he⟩ := A.rigid x d low
    obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp (by simpa using low 0)
    have hq : Q∣e := by
      apply (B j).rigid (x/P) e
      intro i
      have hi := hall i
      have ha : A.color (x+(i.val:ℤ)*d)=some j := by
        rw [he,show (i.val:ℤ)*(P*e)=P*((i.val:ℤ)*e) by ring,A.periodic]; exact hj
      change ((A.color (x+(i.val:ℤ)*d)).bind (fun a => (B a).color ((x+(i.val:ℤ)*d)/P))).isSome at hi
      rw [ha] at hi
      simpa only [Option.bind_some,he,divide_step hp] using hi
    obtain ⟨k,hk⟩ := hq
    exact ⟨k,by rw [he,hk]; ring⟩

theorem selected_value {P Q : ℤ} (hp : 0<P) (A : Ruler P) (B : ℤ → Ruler Q)
    (x z j : ℤ) (h : A.color x=some j) :
    (selectRuler hp A B).color (x%P+P*z)=(B j).color z := by
  change (A.color _).bind _=_
  rw [A.periodic,residue_color,h,Int.add_mul_ediv_left _ _ hp.ne',
    Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp),zero_add]
  rfl

/-- Every target can use both types of one prescribed auxiliary color. -/
def Paired {P : ℤ} (A : Ruler P) (C : ℤ) : Prop :=
  ∀ k : ℤ, 0≤k → k<C → ∀ t : ℤ, ∃ a b : ℤ, a+b=t ∧
    A.color a=some (2*k) ∧ A.color b=some (2*k+1)

theorem paired_stack {P Q C : ℤ} (hp : 0<P) (A : Ruler P) (B : Ruler Q)
    (hA : Mixed A) (hB : Basis B C) :
    Paired (stack hp A B (fun u v => u+2*v)) C := by
  intro k hk hk' t
  obtain ⟨a,b,hs,ha,hb⟩ := hA t
  obtain ⟨c,d,he,hc,hd,_⟩ := hB k hk hk' (a/P+b/P)
  refine ⟨a%P+P*c,b%P+P*d,(digits_sum a b c d he).trans hs,?_,?_⟩
  · rw [stack_value,ha,hc]; simp [joinColor]
  · rw [stack_value,hb,hd]; simp [joinColor,add_comm]

theorem paired_supply (n : ℕ) :
    ∃ A : Ruler (79*6241^(n+1)), Paired A (2^(n+1)) := by
  obtain ⟨B,hB⟩ := many_rulers n
  exact ⟨_,paired_stack (by decide) seed B seed_mixed hB⟩

/-- A family of cyclically four-free layers containing every three-point
neighborhood in at least one layer. -/
structure Guards (Q K : ℤ) where
  layer : ℤ → ℤ → Prop
  periodic : ∀ j x u, layer j (x+Q*u) ↔ layer j x
  rigid : ∀ j x d, (∀ i : Fin 4, layer j (x+(i.val:ℤ)*d)) → Q∣d
  cover : ∀ x : ℤ, ∃ i : ℤ, 0 ≤ i ∧ i < K ∧ ∀ z : ℤ, |z-x|≤1 → layer i z

noncomputable def guardRuler {Q K : ℤ} (G : Guards Q K) (i : ℤ) : Ruler Q := by
  classical
  exact {
    color := fun x => if G.layer i x then some 0 else none
    periodic := fun x q => by simp [G.periodic]
    rigid := fun x d h => G.rigid i x d fun j => by
      have hj := h j
      by_contra bad
      simp [bad] at hj }

theorem guard_value {Q K : ℤ} (G : Guards Q K) (i z : ℤ) (h : G.layer i z) :
    (guardRuler G i).color z=some 0 := by classical simp [guardRuler,h]

/-- Every requested label occurs at a specified representative. -/
def Available {Q : ℤ} (E : Ruler Q) (C : ℤ) : Prop :=
  ∀ j : ℤ, 0≤j → j<C → ∃ e : ℤ, 0≤e ∧ e<Q ∧ E.color e=some j

end LTS142.Rulers
