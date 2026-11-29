import SymmetricCeilings

namespace LTS142.DigitCeiling
open Finset

/-- An AP with equal coordinate frequencies at every position. -/
def Witness {p : ℕ} [NeZero p] (k : ℕ) (D : Finset (ZMod p)) : Prop :=
  ∃ (n : ℕ) (a d : Fin n → ZMod p) (T : ZMod p → ℕ), (∃ j, d j≠0) ∧
    (∀ i : Fin k, ∀ z, tally (fun j => a j+(i.val:ZMod p)*d j) z=T z) ∧
    ∀ (i : Fin k) j, a j+(i.val:ZMod p)*d j∈D

theorem persistent_of_witness {p k : ℕ} [Fact p.Prime] (hk : 2≤k) (hp : k≤p)
    (D : Finset (ZMod p)) (hw : Witness k D) : Persistent k D := by
  obtain ⟨n,a,d,T,nz,counts,inside⟩ := hw
  apply persistent_of_array hk hp D a d nz T counts
  intro c; simpa using inside ⟨0,by omega⟩ c

theorem witness_of_type {p k n : ℕ} [Fact p.Prime] (hk : 2≤k)
    (D : Finset (ZMod p)) (T : ZMod p → ℕ) (supp : ∀ z, 0<T z → z∈D)
    (bad : ¬(typeSet (n:=n) T).IsAPOfLengthFree k) : Witness k D := by
  classical
  unfold Set.IsAPOfLengthFree at bad
  push Not at bad
  obtain ⟨t,sub,⟨a,d,hcard,eq⟩,_⟩ := bad
  have inside (i : Fin k) : a+i.val • d∈typeSet T := by
    apply sub; rw [eq]; exact ⟨i.val,by exact_mod_cast i.isLt,rfl⟩
  have counts (i : Fin k) (z : ZMod p) : tally (fun j => a j+(i.val:ZMod p)*d j) z=T z := by
    have funEq : (fun j => a j+(i.val:ZMod p)*d j)=a+i.val • d := by funext j; simp [nsmul_eq_mul]
    rw [funEq,tally_eq_count]; exact inside i z
  refine ⟨n,a,d,T,?_,counts,?_⟩
  · by_contra! allzero
    have hd : d=0 := funext allzero
    have subs : t⊆{a} := by rw [eq]; rintro v ⟨i,_,rfl⟩; simp [hd]
    have h := Set.encard_le_encard subs
    have smallEN : (k:ℕ∞)≤1 := by rw [←hcard,ENat.card_coe_set_eq]; simpa using h
    have small : k≤1 := by exact_mod_cast smallEN
    omega
  · intro i j
    apply supp; rw [←counts i]; unfold tally
    have b := single_le_sum (s:=univ) (f:=fun u : Fin n => if a u+(i.val:ZMod p)*d u=a j+(i.val:ZMod p)*d j then 1 else (0:ℕ))
      (fun _ _ => Nat.zero_le _) (mem_univ j)
    simpa using b

theorem weighted_tally {C V : Type*} [Fintype C] [Fintype V] [DecidableEq V]
    (v : C → V) (f : V → ℤ) : ∑ c, f (v c)=∑ x, (tally v x:ℤ)*f x := by
  classical
  unfold tally
  push_cast
  simp_rw [sum_mul]; rw [sum_comm]
  simp [ite_mul]

/-- Strict separation of the nonconstant rows excludes any balanced witness.
The coefficients on constant rows sum to zero. -/
theorem no_witness_of_potential {p k : ℕ} [Fact p.Prime] (D : Finset (ZMod p))
    (s : Fin k → ℤ) (hs : ∑ i, s i=0) (f : ZMod p → ℤ)
    (positive : ∀ a d : ZMod p, d≠0 → (∀ i : Fin k, a+(i.val:ZMod p)*d∈D) →
      0<∑ i : Fin k, s i*f (a+(i.val:ZMod p)*d)) : ¬Witness k D := by
  rintro ⟨n,a,d,T,⟨j,hj⟩,counts,inside⟩
  let row (i : Fin k) (c : Fin n) := a c+(i.val:ZMod p)*d c
  let F (c : Fin n) := ∑ i, s i*f (row i c)
  have wt (i : Fin k) : ∑ c, f (row i c)=∑ z, (T z:ℤ)*f z := by
    rw [weighted_tally]; simp only [row,counts]
  have zero : ∑ c, F c=0 := by
    unfold F; rw [sum_comm]; simp_rw [←mul_sum,wt]; rw [←sum_mul,hs,zero_mul]
  have pos (c : Fin n) (hc : d c≠0) : 0<F c := positive _ _ hc (fun i => inside i c)
  have nonneg (c : Fin n) : 0≤F c := by
    by_cases hc : d c=0
    · simp [F,row,hc,←sum_mul,hs]
    · exact (pos c hc).le
  have h := single_le_sum (s:=univ) (f:=F) (fun c _ => nonneg c) (mem_univ j)
  have h' := pos j hj; omega

end LTS142.DigitCeiling
