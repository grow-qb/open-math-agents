import PeriodicRuler

namespace LTS142.Rulers

def NoFour (S : ℤ → Prop) : Prop :=
  ∀ x d : ℤ, (∀ i : Fin 4, S (x+(i.val:ℤ)*d)) → d=0

/-- Select an upper layer using the color of the lower residue. -/
def attached {P : ℤ} (A : Ruler P) (H : ℤ → ℤ → Prop) (x : ℤ) : Prop :=
  ∃ j : ℤ, A.color x=some j ∧ H j (x/P)

theorem attached_free {P : ℤ} (hP : 0<P) (A : Ruler P) (H : ℤ → ℤ → Prop)
    (hH : ∀ j, NoFour (H j)) : NoFour (attached A H) := by
  intro x d hall
  have hlow : ∀ i : Fin 4, (A.color (x+(i.val:ℤ)*d)).isSome := by
    intro i
    obtain ⟨j,hj,_⟩ := hall i
    simp [hj]
  obtain ⟨e,he⟩ := A.rigid x d hlow
  obtain ⟨j,hj,_⟩ := hall 0
  have hx : A.color x=some j := by simpa using hj
  have hhigh : e=0 := by
    apply hH j (x/P) e
    intro i
    obtain ⟨k,hk,hh⟩ := hall i
    have eq : A.color (x+(i.val:ℤ)*d)=A.color x := by
      rw [he,show (i.val:ℤ)*(P*e)=P*((i.val:ℤ)*e) by ring,A.periodic]
    rw [eq,hx] at hk
    cases hk
    simpa only [he,divide_step hP] using hh
  simp [he,hhigh]

theorem short_representatives {P C : ℤ} (hP : 0<P) (A : Ruler P) (hA : Basis A C)
    {j : ℤ} (hj : 0≤j) (hj' : j<C) (x : ℤ) :
    ∃ d : ℤ, 0<d ∧ d<P ∧ A.color (x-d)=some j ∧ A.color (x+d)=some j := by
  obtain ⟨a,b,hs,ha,hb,hd⟩ := hA j hj hj' (2*x)
  let d := (x-a)%P
  let k := (x-a)/P
  have hdivision : d+P*k=x-a := Int.emod_add_mul_ediv ..
  have hl : 0≤d := Int.emod_nonneg _ hP.ne'
  have hu : d<P := Int.emod_lt_of_pos _ hP
  have hpos : 0<d := by
    by_contra! hh
    apply hd
    refine ⟨-2*k,?_⟩
    have h0 : d=0 := by omega
    nlinarith only [hdivision,hs,h0]
  refine ⟨d,hpos,hu,?_,?_⟩
  · rw [show x-d=a+P*k by omega,A.periodic]; exact ha
  · rw [show x+d=b+P*(-k) by nlinarith only [hdivision,hs],A.periodic]; exact hb

theorem neighbor_quotient {P : ℤ} (hP : 0<P) {d : ℤ} (hd : |d|≤P) (x : ℤ) :
    |(x+d)/P-x/P|≤1 := by
  have hh := abs_le.mp hd
  have hl : x+P*(-1)≤x+d := by omega
  have hu : x+d≤x+P*1 := by omega
  have h₁ := Int.ediv_le_ediv hP hl
  have h₂ := Int.ediv_le_ediv hP hu
  rw [Int.add_mul_ediv_left _ _ hP.ne'] at h₁ h₂
  rw [abs_le]
  omega

/-- Every integer center whose high quotient admits a full three-neighbor
layer has a positive midpoint step strictly shorter than one low period. -/
theorem attached_local {P C : ℤ} (hP : 0<P) (A : Ruler P) (hA : Basis A C)
    (H : ℤ → ℤ → Prop) (x : ℤ)
    (hc : ∃ j : ℤ, 0≤j ∧ j<C ∧ ∀ z : ℤ, |z-x/P|≤1 → H j z) :
    ∃ d : ℤ, 0<d ∧ d<P ∧ attached A H (x-d) ∧ attached A H (x+d) := by
  obtain ⟨j,hj,hj',layer⟩ := hc
  obtain ⟨d,hd,hu,ha,hb⟩ := short_representatives hP A hA hj hj' x
  refine ⟨d,hd,hu,⟨j,ha,layer _ ?_⟩,⟨j,hb,layer _ ?_⟩⟩
  · simpa only [sub_eq_add_neg] using neighbor_quotient hP (d:=-d) (by rw [abs_neg,abs_of_pos hd]; omega) x
  · exact neighbor_quotient hP (by rw [abs_of_pos hd]; omega) x

end LTS142.Rulers
