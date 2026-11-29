import BalancedWalk
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace LTS142.DigitCeiling
open Finset
variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D]

def score (F : I → D → ℤ) (v : I → D) := ∑ i, F i (v i)

theorem energy_step {F : I → D → ℤ} (h : Centered F) (v : I → D) :
    potential (nextTable F v)=potential F+2*(Fintype.card D:ℤ)*score F v+
      (Fintype.card I:ℤ)*(Fintype.card D:ℤ)*((Fintype.card D:ℤ)-1) := by
  classical
  let q : ℤ := Fintype.card D
  have e (i : I) (x : D) : (nextTable F v i x)^2=(F i x)^2-2*F i x+1+
      (if x=v i then 2*q*F i (v i)+q^2-2*q else 0) := by
    by_cases hx : x=v i <;> simp [nextTable,jump,hx,q] <;> ring
  have row (i : I) : ∑ x, (nextTable F v i x)^2=
      (∑ x, (F i x)^2)+2*q*F i (v i)+q*(q-1) := by
    simp only [e,sum_add_distrib,sum_sub_distrib,←mul_sum,h i,mul_zero,sub_zero,
      sum_ite_eq',mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul,mul_one]
    dsimp [q]; ring
  unfold potential score
  simp_rw [row]
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
  dsimp [q]; ring

omit [Fintype I] [DecidableEq D] in
theorem centered_upper {F : I → D → ℤ} (hf : Centered F) {H : ℤ} (hH : 0≤H)
    (lower : ∀ i x, -H≤F i x) (i : I) (x : D) : F i x≤(Fintype.card D:ℤ)*H := by
  have h := single_le_sum (f:=fun y => F i y+H) (fun y _ => by have := lower i y; omega) (mem_univ x)
  simp only [sum_add_distrib,hf i,sum_const,card_univ,nsmul_eq_mul,zero_add] at h
  omega

/-- A negative test against every nonconstant centered table gives an exact
positive balanced array, provided the saving is at least the depth of
the table's deepest negative cell divided by a fixed constant. -/
theorem balance_from_score [Nonempty I] [Nonempty D] (valid : (I → D) → Prop)
    (p : ℕ) (hp : 0<p) (available : ∃ v, valid v)
    (test : ∀ F : I → D → ℤ, Centered F → ∀ M : ℤ, 0<M → (∀ i x, -M≤F i x) →
      (∃ i x, F i x= -M) → ∃ v, valid v ∧ (p:ℤ)*score F v≤ -M) :
    ∃ (n : ℕ) (v : ℕ → I → D), 0<n ∧ (∀ j<n, valid (v j)) ∧
      ∀ i x, Fintype.card D*((range n).filter (fun j => v j i=x)).card=n := by
  classical
  let q : ℤ := Fintype.card D
  let k : ℤ := Fintype.card I
  let H : ℤ := (p:ℤ)*k*q
  let C : ℤ := (q+1)*(H+1)+q+1
  have hq : 0<q := by dsimp [q]; exact_mod_cast Fintype.card_pos (α:=D)
  have hk : 0<k := by dsimp [k]; exact_mod_cast Fintype.card_pos (α:=I)
  have hp' : (0:ℤ)<p := by exact_mod_cast hp
  have hH : 0<H := by dsimp [H]; positivity
  have hc : 0<C := by dsimp [C]; positivity
  apply balanced_from_descent valid (k*q*C^2) (by positivity)
  intro F hf
  obtain ⟨z,_,hm⟩ := exists_min_image univ (fun w : I×D => F w.1 w.2) univ_nonempty
  let M := -(F z.1 z.2)
  have hi : ∀ i x, -M≤F i x := by
    intro i x; simpa [M] using hm (i,x) (mem_univ _)
  by_cases big : H≤M
  · obtain ⟨v,hv,hs⟩ := test F hf M (hH.trans_le big) hi ⟨z.1,z.2,by simp [M]⟩
    have s : score F v≤ -(k*q) := by
      apply le_of_mul_le_mul_left (a:=(p:ℤ)) _ hp'
      dsimp only [H] at big; nlinarith only [hs,big]
    refine ⟨v,hv,Or.inl ?_⟩
    rw [energy_step hf]
    change potential F+2*q*score F v+k*q*(q-1)≤potential F
    nlinarith only [mul_le_mul_of_nonneg_left s (show 0≤2*q by omega),
      mul_pos hk hq, mul_nonneg hk.le (sq_nonneg q)]
  · obtain ⟨v,hv⟩ := available
    have low : ∀ i x, -H≤F i x := fun i x => (by have := hi i x; omega)
    have bd (i : I) (x : D) : (nextTable F v i x)^2≤C^2 := by
      have hl := low i x
      have hh := centered_upper hf hH.le low i x
      change F i x≤q*H at hh
      have lj : -1≤jump v i x := by unfold jump; split <;> dsimp [q] at hq <;> omega
      have hj : jump v i x≤q := by unfold jump; split <;> dsimp [q] at * <;> omega
      have p0 : 0≤q*H := (mul_pos hq hH).le
      have e1 : -C≤nextTable F v i x := by dsimp only [C,nextTable]; nlinarith
      have e2 : nextTable F v i x≤C := by dsimp only [C,nextTable]; nlinarith
      nlinarith only [mul_nonneg (sub_nonneg.mpr e2) (show 0≤C+nextTable F v i x by omega)]
    have total := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun x _ => bd i x))
    simp only [sum_const,card_univ,nsmul_eq_mul] at total
    refine ⟨v,hv,Or.inr ?_⟩
    simpa only [potential,k,q,mul_assoc] using total

end LTS142.DigitCeiling
