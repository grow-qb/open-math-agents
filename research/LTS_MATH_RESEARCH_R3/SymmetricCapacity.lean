import OrbitWitness

namespace LTS142.DigitCeiling
open Finset

theorem cube_card {p n : ℕ} [NeZero p] (D : Finset (ZMod p)) :
    (univ.filter (fun w : Fin n → ZMod p => ∀ i, w i∈D)).card=D.card^n := by
  classical
  let U := univ.filter (fun w : Fin n → ZMod p => ∀ i, w i∈D)
  let e : ↑U ≃ (Fin n → ↑D) :=
    { toFun := fun w i => ⟨w.val i,(mem_filter.mp w.property).2 i⟩
      invFun := fun w => ⟨fun i => (w i).val,mem_filter.mpr ⟨mem_univ _,fun i => (w i).property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using Fintype.card_congr e

theorem bounded_tally {p n : ℕ} [NeZero p] (w : Fin n → ZMod p) (z : ZMod p) : tally w z≤n := by
  rw [tally_eq_count]; exact (card_filter_le _ _).trans_eq (by simp)

theorem free_one_type {p k n : ℕ} [Fact p.Prime] (hk : 2≤k) {D : Finset (ZMod p)}
    (good : ¬Witness k D) (A : Finset (Fin n → ZMod p)) (T : ZMod p → ℕ)
    (inside : ∀ w∈A, ∀ j, w j∈D) (type : ∀ w∈A, ∀ z, tally w z=T z) :
    (A:Set (Fin n → ZMod p)).IsAPOfLengthFree k := by
  classical
  intro t ht hap
  obtain ⟨a,d,card,he⟩ := hap
  have ha : a∈t := by rw [he]; exact ⟨0,by exact_mod_cast (show 0<k by omega),by simp⟩
  have supp (z : ZMod p) (hz : 0<T z) : z∈D := by
    by_contra hn
    have never (i : Fin n) : a i≠z := by rintro eq; exact hn (eq ▸ inside _ (ht ha) i)
    have hh := type a (ht ha) z
    simp [tally,never] at hh; omega
  have sub : (A:Set (Fin n → ZMod p))⊆typeSet T := by
    intro w hw z; exact (tally_eq_count w z).symm.trans (type w hw z)
  have free : (typeSet (n:=n) T).IsAPOfLengthFree k := by
    by_contra bad; exact good (witness_of_type hk D T supp bad)
  exact free t (ht.trans sub) ⟨a,d,card,he⟩

/-- A single complete type attains the admissible alphabet's exponential
base in every dimension, with a polynomial loss. -/
theorem symmetric_lower {p k : ℕ} [Fact p.Prime] (hk : 2≤k) (D : Finset (ZMod p))
    (good : ¬Witness k D) (n : ℕ) :
    ∃ A : Finset (Fin n → ZMod p), Symmetric A ∧
      (A:Set (Fin n → ZMod p)).IsAPOfLengthFree k ∧ D.card^n≤(n+1)^p*A.card := by
  classical
  let U := univ.filter (fun w : Fin n → ZMod p => ∀ i, w i∈D)
  let profile (w : Fin n → ZMod p) (z : ZMod p) : Fin (n+1) :=
    ⟨tally w z,Nat.lt_succ_of_le (bounded_tally w z)⟩
  let A (T : ZMod p → Fin (n+1)) := U.filter (fun w => profile w=T)
  obtain ⟨T,_,maximal⟩ := exists_max_image univ (fun T => (A T).card) univ_nonempty
  have total : U.card=∑ Q, (A Q).card := card_eq_sum_card_fiberwise (fun w _ => mem_univ (profile w))
  have size := sum_le_sum (s:=univ) (g:=fun _ : ZMod p → Fin (n+1) => (A T).card) maximal
  have cube : U.card=D.card^n := cube_card D
  have inside (w : Fin n → ZMod p) (hw : w∈A T) := (mem_filter.mp (mem_filter.mp hw).1).2
  have count (w : Fin n → ZMod p) (hw : w∈A T) (z : ZMod p) : tally w z=(T z).val :=
    congrArg Fin.val (congrFun (mem_filter.mp hw).2 z)
  refine ⟨A T,?_,free_one_type hk good (A T) (fun z => (T z).val) inside count,?_⟩
  · intro w hw e; apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _,fun j => inside w hw (e j)⟩,?_⟩
    funext z; apply Fin.ext; exact (tally_reindex e w z).trans (count w hw z)
  · rw [←cube,total]
    simpa only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,nsmul_eq_mul,Nat.cast_id] using size

/-- The exponential capacity of all symmetric families agrees, up to
polynomial factors, with the size of a largest witness-free alphabet. -/
theorem capacity_sandwich {p k : ℕ} [Fact p.Prime] (hk : 2≤k) (hp : k≤p)
    (D : Finset (ZMod p)) (hd : 0<D.card) (good : ¬Witness k D)
    (largest : ∀ S : Finset (ZMod p), D.card<S.card → Witness k S) :
    (∀ n, ∃ A : Finset (Fin n → ZMod p), Symmetric A ∧
      (A:Set (Fin n → ZMod p)).IsAPOfLengthFree k ∧ D.card^n≤(n+1)^p*A.card) ∧
    ∃ M : ℕ, ∀ n (A : Finset (Fin n → ZMod p)), Symmetric A →
      (A:Set (Fin n → ZMod p)).IsAPOfLengthFree k →
        A.card≤(p+1)^D.card*D.card^n*(n+1)^(M*p) :=
  ⟨symmetric_lower hk D good,uniform_symmetric_bound hd (fun E he => persistent_of_witness hk hp E (largest E he))⟩

end LTS142.DigitCeiling
