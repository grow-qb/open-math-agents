import ExtensionRows

namespace LTS142.ExtensionGraph
open Finset

/-- A box of side m+1 has an integer point away from any m nonzero
linear hyperplanes. The dimension is arbitrary. -/
theorem grid_projection {T : Type*} [Fintype T] (n : ℕ) (v : T → Fin n → ℤ) :
    ∃ b : Fin n → Fin (Fintype.card T+1), ∀ t,
      (∃ i, v t i≠0) → (∑ i, v t i*((b i).val:ℤ))≠0 := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0,by rintro t ⟨i,_⟩; exact Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨tail,ht⟩ := ih (fun t i => v t i.succ)
    let rest (t : T) := ∑ i : Fin n, v t i.succ*((tail i).val:ℤ)
    let bad (t : T) := univ.filter (fun x : Fin (Fintype.card T+1) => v t 0≠0 ∧ v t 0*(x.val:ℤ)+rest t=0)
    have small (t : T) : (bad t).card≤1 := by
      apply card_le_one.mpr; intro x hx y hy
      obtain ⟨h,hx⟩ := (mem_filter.mp hx).2
      obtain ⟨_,hy⟩ := (mem_filter.mp hy).2
      apply Fin.ext; exact_mod_cast mul_left_cancel₀ h (show v t 0*(x.val:ℤ)=v t 0*(y.val:ℤ) by omega)
    let excluded := univ.biUnion bad
    have upper : excluded.card≤Fintype.card T := card_biUnion_le.trans
      ((sum_le_sum (s:=univ) (fun t _ => small t)).trans_eq (by simp))
    have ex : excludedᶜ.Nonempty := by apply card_pos.mp; rw [card_compl,Fintype.card_fin]; omega
    obtain ⟨x,hx⟩ := ex
    refine ⟨Fin.cons x tail,?_⟩
    intro t he
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    by_cases h : v t 0=0
    · rw [h,zero_mul,zero_add]
      apply ht t
      obtain ⟨i,hi⟩ := he
      exact Fin.cases (fun hz => (hz h).elim) (fun j hz => ⟨j,hz⟩) i hi
    · intro eq
      exact mem_compl.mp hx (mem_biUnion.mpr ⟨t,mem_univ _,mem_filter.mpr ⟨mem_univ _,h,eq⟩⟩)

def projectionBound (n : ℕ) := (3*n^2)^3

theorem triple_card (n : ℕ) : Fintype.card (Row n × Row n × Row n)=projectionBound n := by
  have rows : Fintype.card (Row n)=n*n*3 := by
    let e : Row n ≃ (Fin n × Fin n × Fin 3) :=
      { toFun := fun r => (r.head,r.tail,r.tag)
        invFun := fun r => ⟨r.1,r.2.1,r.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa [mul_assoc] using Fintype.card_congr e
  simp [rows,projectionBound]; ring

def linear {n : ℕ} (b : Fin n → ℤ) (r : Row n) :=
  weight r*b r.head+(1-weight r)*b r.tail

theorem eval_linear {n : ℕ} (b : Fin n → ℤ) (r : Row n) :
    ∑ j, coord r j*b j=linear b r := by
  classical
  simp [coord,atom,linear,add_mul,sum_add_distrib,mul_assoc,ite_mul,←mul_sum]

/-- A single small integer projection preserves every midpoint equation
among all rows, simultaneously for every possible graph on the vertices. -/
theorem faithful_projection (n : ℕ) :
    ∃ b : Fin n → ℤ, (∀ i, 0≤b i ∧ b i≤projectionBound n) ∧
      ∀ a c d : Row n, linear b a+linear b d=2*linear b c →
        ∀ j, coord a j+coord d j=2*coord c j := by
  classical
  let v (t : Row n × Row n × Row n) (i : Fin n) := coord t.1 i+coord t.2.2 i-2*coord t.2.1 i
  obtain ⟨b,good⟩ := grid_projection n v
  let w (i : Fin n) : ℤ := (b i).val
  refine ⟨w,?_,?_⟩
  · intro i; have h := (Nat.lt_succ_iff.mp (b i).isLt).trans_eq (triple_card n)
    dsimp [w]; exact ⟨by positivity,by exact_mod_cast h⟩
  · intro a c d eq j
    by_contra no
    have h := good (a,c,d) ⟨j,by dsimp [v]; omega⟩
    apply h
    change (∑ i, (coord a i+coord d i-2*coord c i)*w i)=0
    simp only [sub_mul,add_mul,sum_add_distrib,sum_sub_distrib,mul_assoc,←mul_sum,eval_linear]
    omega

end LTS142.ExtensionGraph
