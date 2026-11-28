import ExceptionalDigit
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import FormalConjecturesForMathlib.Combinatorics.AP.Basic

namespace LTS142.Exceptional
open Finset

def paperDigit {p : ℕ} (a : ZMod p) : Prop :=
  a.val≤(p-1)/2 ∨ a.val=(p+3)/2

noncomputable def count {p n : ℕ} (v : Fin n → ZMod p) (a : ZMod p) : ℕ := by
  classical
  exact (univ.filter fun i => v i=a).card

/-- Every entry belongs to the specified digit set and every allowed digit
occurs exactly n / ((p+3)/2) times, as in Definition 2.1 and Conjecture 2.4. -/
def paperSet (p n : ℕ) : Set (Fin n → ZMod p) :=
  {v | (∀ i, paperDigit (v i)) ∧ ∀ a, paperDigit a → count v a=n/((p+3)/2)}

theorem weighted_count {p n : ℕ} [NeZero p] (v : Fin n → ZMod p) (f : ZMod p → ℤ) :
    ∑ i, f (v i) = ∑ a, (count v a:ℤ)*f a := by
  classical
  rw [← Finset.sum_fiberwise univ v (fun i => f (v i))]
  apply sum_congr rfl
  intro a _
  calc
    _ = ∑ _i ∈ univ.filter (fun i => v i=a), f a := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ = _ := by simp [count]

theorem constant_energy {p n : ℕ} [NeZero p] {v w : Fin n → ZMod p}
    (hv : v∈paperSet p n) (hw : w∈paperSet p n) (f : ZMod p → ℤ) :
    ∑ i, f (v i) = ∑ i, f (w i) := by
  classical
  rw [weighted_count,weighted_count]
  apply sum_congr rfl
  intro a _
  by_cases ha : paperDigit a
  · rw [hv.2 a ha,hw.2 a ha]
  · have empty (s : Fin n → ZMod p) (hs : s∈paperSet p n) : count s a=0 := by
      simp only [count,card_eq_zero,filter_eq_empty_iff]
      intro i _ he
      exact ha (he ▸ hs.1 i)
    rw [empty v hv,empty w hw]

/-- Zero step for any four positions in the balanced digit set.
The modulus may be composite and the dimension is unrestricted. -/
theorem balanced_no_step {p n : ℕ} (hp : 13≤p) (hp₁ : p%4=1)
    (a d : Fin n → ZMod p) (h : ∀ k : ℕ, k<4 → a+k•d∈paperSet p n) : d=0 := by
  classical
  let q := p/4
  have hq : (3:ℤ)≤q := by dsimp [q]; omega
  have hpe : (p:ℤ)=4*(q:ℤ)+1 := by dsimp [q]; omega
  let : NeZero p := ⟨by omega⟩
  let x (k : ℕ) := a+k•d
  let lift (k : ℕ) (i : Fin n) : ℤ := ((x k i).val:ℤ)
  have hallow (k : ℕ) (hk : k<4) (i : Fin n) : Allowed q (lift k i) := by
    have hv := (h k hk).1 i
    change (x k i).val≤(p-1)/2 ∨ (x k i).val=(p+3)/2 at hv
    unfold Allowed lift
    omega
  have hmod (k : ℕ) (i : Fin n) : (4*(q:ℤ)+1)∣lift k i-2*lift (k+1) i+lift (k+2) i := by
    rw [← hpe,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [lift,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,ZMod.natCast_zmod_val]
    dsimp [x]
    simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring
  have curv (i : Fin n) := curvature hq (hallow 0 (by decide) i) (hallow 1 (by decide) i)
    (hallow 2 (by decide) i) (hallow 3 (by decide) i) (hmod 0 i) (hmod 1 i)
  have he (k : ℕ) (hk : k<4) : ∑ i, score q (lift k i) = ∑ i, score q (lift 0 i) :=
    constant_energy (h k hk) (h 0 (by decide)) (fun c => score q c.val)
  have hs := sum_le_sum (s:=univ) fun i _ => curv i
  simp only [sum_sub_distrib,sum_add_distrib,he 1 (by decide),he 2 (by decide),he 3 (by decide)] at hs
  funext i
  have hone : (lift 1 i-lift 0 i)^2 ≤ ∑ j, (lift 1 j-lift 0 j)^2 :=
    single_le_sum (f:=fun j => (lift 1 j-lift 0 j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hl : lift 1 i=lift 0 i := by nlinarith only [hs,hone,sq_nonneg (lift 1 i-lift 0 i)]
  have hv : (x 1 i).val=(x 0 i).val := by dsimp only [lift] at hl; exact_mod_cast hl
  have hx := congrArg (fun t : ℕ => (t:ZMod p)) hv
  simpa [x] using hx

/-- Elsholtz–Klahn–Lipnik, Conjecture 2.4 (2022 preprint; 2023 journal).
The result here holds for every p≥13 congruent to 1 modulo 4. -/
theorem paper_conjecture {p n : ℕ} (hp : 13≤p) (hp₁ : p%4=1) :
    (paperSet p n).IsAPOfLengthFree 4 := by
  intro t ht hap
  obtain ⟨a,d,hc,he⟩ := hap
  have hm (k : ℕ) (hk : k<4) : a+k•d∈t := by
    rw [he]
    exact ⟨k,by exact_mod_cast hk,rfl⟩
  have hd := balanced_no_step hp hp₁ a d fun k hk => ht (hm k hk)
  have hsub : t⊆{a} := by
    rw [he]; rintro v ⟨k,_,rfl⟩
    simp [hd]
  have hh := Set.encard_le_encard hsub
  rw [← hc,ENat.card_coe_set_eq]
  simpa using hh

end LTS142.Exceptional
