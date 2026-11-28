import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A colored periodic set is called a ruler here when its only modular
four-term progressions have zero step. Fibers with all restricted sums
will be used to implant local midpoint witnesses inside four-free sets. -/
namespace LTS142.Rulers

structure Ruler (P : ℤ) where
  color : ℤ → Option ℤ
  periodic : ∀ x q, color (x+P*q)=color x
  rigid : ∀ x d, (∀ i : Fin 4, (color (x+(i.val:ℤ)*d)).isSome) → P∣d

def joinColor (f : ℤ → ℤ → ℤ) : Option ℤ → Option ℤ → Option ℤ
  | some a, some b => some (f a b)
  | _, _ => none

theorem join_some (f : ℤ → ℤ → ℤ) (a b : Option ℤ) :
    (joinColor f a b).isSome ↔ a.isSome ∧ b.isSome := by
  cases a <;> cases b <;> simp [joinColor]

theorem residue_color {P : ℤ} (A : Ruler P) (x : ℤ) : A.color (x%P)=A.color x := by
  have h := A.periodic (x%P) (x/P)
  rw [Int.emod_add_mul_ediv] at h
  exact h.symm

theorem divide_step {P : ℤ} (hp : 0<P) (x i e : ℤ) :
    (x+i*(P*e))/P=x/P+i*e := by
  rw [show i*(P*e)=P*(i*e) by ring,Int.add_mul_ediv_left _ _ (ne_of_gt hp)]

/-- Read the low digit followed by the quotient. A four-term progression
first forces divisibility by the low modulus and then by the high modulus. -/
def stack {P Q : ℤ} (hP : 0<P) (A : Ruler P) (B : Ruler Q) (f : ℤ → ℤ → ℤ) : Ruler (P*Q) where
  color x := joinColor f (A.color x) (B.color (x/P))
  periodic x k := by
    change joinColor f (A.color (x+P*Q*k)) (B.color ((x+P*Q*k)/P))=_
    rw [mul_assoc,A.periodic,Int.add_mul_ediv_left _ _ (ne_of_gt hP),B.periodic]
  rigid x d h := by
    have hlow (i : Fin 4) := (join_some f _ _).mp (h i)
    obtain ⟨e,he⟩ := A.rigid x d fun i => (hlow i).1
    have hhigh : Q∣e := by
      apply B.rigid (x/P) e
      intro i
      simpa only [he,divide_step hP] using (hlow i).2
    obtain ⟨s,hs⟩ := hhigh
    exact ⟨s,by rw [he,hs]; ring⟩

/-- Every target is the sum of two differently colored digits. -/
def Mixed {P : ℤ} (A : Ruler P) : Prop :=
  ∀ t : ℤ, ∃ a b : ℤ, a+b=t ∧ A.color a=some 0 ∧ A.color b=some 1

/-- In each of the indicated colors, every target has two representatives
with distinct residues. The equality is in the integers. -/
def Basis {P : ℤ} (A : Ruler P) (C : ℤ) : Prop :=
  ∀ j : ℤ, 0≤j → j<C → ∀ t : ℤ, ∃ a b : ℤ,
    a+b=t ∧ A.color a=some j ∧ A.color b=some j ∧ ¬ P∣a-b

theorem stack_value {P Q : ℤ} (hP : 0<P) (A : Ruler P) (B : Ruler Q)
    (f : ℤ → ℤ → ℤ) (x v : ℤ) :
    (stack hP A B f).color (x%P+P*v)=joinColor f (A.color x) (B.color v) := by
  change joinColor f (A.color (x%P+P*v)) (B.color ((x%P+P*v)/P))=_
  rw [A.periodic,residue_color,Int.add_mul_ediv_left _ _ hP.ne',
    Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ hP.ne') (Int.emod_lt_of_pos _ hP),zero_add]

theorem digits_sum {P : ℤ} (a b u v : ℤ) (h : u+v=a/P+b/P) :
    (a%P+P*u)+(b%P+P*v)=a+b := by
  have ha := Int.emod_add_mul_ediv a P
  have hb := Int.emod_add_mul_ediv b P
  have he := congrArg (fun z:ℤ => P*z) h
  nlinarith only [ha,hb,he]

theorem low_nondvd {P Q a b u v : ℤ} (hd : ¬P∣a-b) :
    ¬P*Q∣(a%P+P*u)-(b%P+P*v) := by
  rintro ⟨k,hk⟩
  apply hd
  refine ⟨Q*k-u+v+a/P-b/P,?_⟩
  have ha := Int.emod_add_mul_ediv a P
  have hb := Int.emod_add_mul_ediv b P
  nlinarith only [ha,hb,hk]

/-- Swapping the order of a mixed pair in the second digit gives each of
two fibers a representation of every integer sum. -/
theorem two_colors {P : ℤ} (hP : 0<P) (A : Ruler P) (mix : Mixed A) :
    Basis (stack hP A A (fun a b => (a+b)%2)) 2 := by
  intro j hj hj' t
  obtain ⟨a,b,ht,ha,hb⟩ := mix t
  obtain ⟨u,v,hs,hu,hv⟩ := mix (a/P+b/P)
  have hd : ¬P∣a-b := by
    rintro ⟨k,hk⟩
    have he : a=b+P*k := by omega
    rw [he,A.periodic,hb] at ha
    contradiction
  interval_cases j
  · refine ⟨a%P+P*u,b%P+P*v,(digits_sum a b u v hs).trans ht,?_,?_,low_nondvd hd⟩
    · rw [stack_value,ha,hu]; rfl
    · rw [stack_value,hb,hv]; rfl
  · refine ⟨a%P+P*v,b%P+P*u,(digits_sum a b v u (by omega)).trans ht,?_,?_,low_nondvd hd⟩
    · rw [stack_value,ha,hv]; rfl
    · rw [stack_value,hb,hu]; rfl

/-- A product realizes every ordered pair of colors and retains complete
restricted sum coverage for each product color. -/
theorem multiply_colors {P Q C E : ℤ} (hP : 0<P) (hC : 0<C)
    (A : Ruler P) (B : Ruler Q) (hA : Basis A C) (hB : Basis B E) :
    Basis (stack hP A B (fun a b => a+C*b)) (C*E) := by
  intro j hj hj' t
  have h₁ := Int.emod_nonneg j hC.ne'
  have h₂ := Int.emod_lt_of_pos j hC
  have h₃ := Int.ediv_nonneg hj hC.le
  have h₄ : j/C<E := (Int.ediv_lt_iff_lt_mul hC).mpr (by simpa [mul_comm] using hj')
  obtain ⟨a,b,ht,ha,hb,hd⟩ := hA (j%C) h₁ h₂ t
  obtain ⟨u,v,hs,hu,hv,_⟩ := hB (j/C) h₃ h₄ (a/P+b/P)
  refine ⟨a%P+P*u,b%P+P*v,(digits_sum a b u v hs).trans ht,?_,?_,low_nondvd hd⟩
  · rw [stack_value,ha,hu]; simp [joinColor,Int.emod_add_mul_ediv]
  · rw [stack_value,hb,hv]; simp [joinColor,Int.emod_add_mul_ediv]

theorem power_colors {P C : ℤ} (hP : 0<P) (hC : 0<C) (A : Ruler P) (hA : Basis A C)
    (n : ℕ) : ∃ B : Ruler (P^(n+1)), Basis B (C^(n+1)) := by
  induction n with
  | zero =>
    rw [show (0+1:ℕ)=1 by rfl,pow_one,pow_one]
    exact ⟨A,hA⟩
  | succ n ih =>
    obtain ⟨B,hB⟩ := ih
    rw [pow_succ P (n+1),pow_succ C (n+1)]
    exact ⟨_,multiply_colors (pow_pos hP _) (pow_pos hC _) B A hB hA⟩

end LTS142.Rulers
