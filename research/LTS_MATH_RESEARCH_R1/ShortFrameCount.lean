import AffineFrameTransfer
import IntervalWindow
import Mathlib.Data.Fintype.BigOperators

namespace Erdos142Window
open Finset Erdos142Direct
variable {p m : ℕ} [NeZero p]

def grid (p m Q : ℕ) (i : Fin m) : ZMod p := (Q:ZMod p)*(i.val:ZMod p)

omit [NeZero p] in
theorem grid_injective {Q : ℕ} (hQ : IsUnit (Q:ZMod p)) (hm : m ≤ p) :
    Function.Injective (grid p m Q) := by
  intro i j hij
  have h := hQ.mul_right_inj.mp hij
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hm),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hm)] using congrArg ZMod.val h

def shortPairs (A : Finset ℕ) (Q B N : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun z => z.1≠z.2 ∧ (Q:ℤ) ∣ ((z.2:ℤ)-z.1) ∧
    B*((z.2:ℤ)-z.1).natAbs ≤ N ∧ ∃ c ∈ A, (z.1:ℤ)+c=2*(z.2:ℤ)

def withDiagonal (A : Finset ℕ) (Q B N : ℕ) :=
  shortPairs A Q B N ∪ A.image (fun a => (a,a))

theorem diagonal_card (A : Finset ℕ) (Q B N : ℕ) :
    (withDiagonal A Q B N).card ≤ (shortPairs A Q B N).card+A.card :=
  (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)

theorem index_abs (i j : Fin m) : ((i.val:ℤ)-j.val).natAbs < m := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : (j.val : ℤ) ≤ (i.val : ℤ)
  · rw [Int.natAbs_sub_of_nonneg_of_le (by positivity) h]; omega
  · rw [← Int.natAbs_neg, neg_sub,Int.natAbs_sub_of_nonneg_of_le (by positivity) (by omega)]
    omega

theorem grid_frame_mem (A : Finset ℕ) {N Q B : ℕ} (hA : ∀ n∈A,n≤N)
    (hp : 2*N<p) (hB : 0<B) (hwin : B*(Q*m)≤N)
    (i j : Fin m) (x : ZMod p) (hx : x∈liftSet p A)
    (hy : x+(grid p m Q i-grid p m Q j) ∈ liftSet p A)
    (hz : x+2*(grid p m Q i-grid p m Q j) ∈ liftSet p A) :
    (x.val,(x+(grid p m Q i-grid p m Q j)).val)∈withDiagonal A Q B N := by
  let y := x+(grid p m Q i-grid p m Q j)
  let z := x+2*(grid p m Q i-grid p m Q j)
  let e := (i.val:ℤ)-j.val
  let s := (Q:ℤ)*e
  have hxA : x.val∈A := (mem_lift ..).mp hx
  have hyA : y.val∈A := (mem_lift ..).mp hy
  have hzA : z.val∈A := (mem_lift ..).mp hz
  change (x.val,y.val) ∈ _
  by_cases hd : x.val=y.val
  · apply mem_union_right
    exact mem_image.mpr ⟨x.val,hxA,by simp [hd]⟩
  apply mem_union_left
  have habs : s.natAbs ≤ Q*m := by
    dsimp [s,e]; rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (index_abs i j).le
  have hQN : Q*m≤N := le_trans (Nat.le_mul_of_pos_left _ hB) hwin
  have hs' : s.natAbs ≤ N := habs.trans hQN
  have hs'₁ := Int.le_natAbs (a := s)
  have hs'₂ := Int.le_natAbs (a := -s)
  rw [Int.natAbs_neg] at hs'₂
  have hsmod : (s:ZMod p)=grid p m Q i-grid p m Q j := by
    dsimp [s,e,grid]; push_cast; ring
  have hstep : (p:ℤ) ∣ (y.val:ℤ)-x.val-s := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    simp only [ZMod.natCast_zmod_val,hsmod,y]; ring
  have hmid : (p:ℤ) ∣ (x.val:ℤ)+z.val-2*y.val := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    simp only [ZMod.natCast_zmod_val,y,z]; ring
  have h₁ := hA _ hxA
  have h₂ := hA _ hyA
  have h₃ := hA _ hzA
  have ⟨hxy,hyz⟩ := Erdos142Frames.lift_ambient_frame
    (N := (N:ℤ)) (by exact_mod_cast hp) (x := (x.val:ℤ)) (y := (y.val:ℤ)) (z := (z.val:ℤ))
    (s := s) (by omega) (by omega) (by omega) (by omega) hstep hmid
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨hxA,hyA⟩,hd,?_,?_,z.val,hzA,by omega⟩
  · rw [hxy]; exact dvd_mul_right _ _
  · rw [hxy]; exact (Nat.mul_le_mul_left B habs).trans hwin

/-- For fixed j, the start and the second entry identify i uniquely. -/
theorem pair_occupancy_budget (v : Fin m → ZMod p) (hv : Function.Injective v)
    (A : Finset (ZMod p)) (P : Finset (ℕ × ℕ))
    (included : ∀ i j x, x∈A → x+(v i-v j)∈A → x+2*(v i-v j)∈A →
      (x.val,(x+(v i-v j)).val) ∈ P) :
    (∑ i, ∑ j, ∑ x, ind A x * ind A (x+(v i-v j))*ind A (x+2*(v i-v j))) ≤
      (m:ℝ)*P.card := by
  classical
  let event := fun (j : Fin m) (t : Fin m × ZMod p) =>
    t.2∈A ∧ t.2+(v t.1-v j)∈A ∧ t.2+2*(v t.1-v j)∈A
  have hcard (j : Fin m) : (univ.filter (event j)).card ≤ P.card := by
    apply card_le_card_of_injOn (fun t : Fin m × ZMod p => (t.2.val,(t.2+(v t.1-v j)).val))
    · intro t ht; obtain ⟨h₁,h₂,h₃⟩ := (mem_filter.mp ht).2
      exact included _ _ _ h₁ h₂ h₃
    · intro a _ b _ he
      have hx := ZMod.val_injective p (congrArg Prod.fst he)
      have hy := ZMod.val_injective p (congrArg Prod.snd he)
      change a.2=b.2 at hx
      change a.2+(v a.1-v j)=b.2+(v b.1-v j) at hy
      rw [hx] at hy
      exact Prod.ext (hv (sub_left_inj.mp (add_left_cancel hy))) hx
  have hcell (j : Fin m) (t : Fin m × ZMod p) :
      ind A t.2*ind A (t.2+(v t.1-v j))*ind A (t.2+2*(v t.1-v j)) =
      (if event j t then 1 else 0 : ℝ) := by
    dsimp [ind,event]
    split <;> split <;> split <;> simp_all
  have hrow (j : Fin m) :
      (∑ i, ∑ x, ind A x*ind A (x+(v i-v j))*ind A (x+2*(v i-v j))) ≤ (P.card:ℝ) := by
    rw [← Fintype.sum_prod_type' (fun i x => ind A x*ind A (x+(v i-v j))*ind A (x+2*(v i-v j)))]
    simp only [hcell]
    calc
      _ = ((univ.filter (event j)).card : ℝ) := Finset.sum_boole (R := ℝ) (event j) univ
      _ ≤ _ := by exact_mod_cast hcard j
  rw [sum_comm]
  exact (sum_le_sum (fun j _ => hrow j)).trans_eq (by simp)

end Erdos142Window
