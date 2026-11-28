import FourFreeEnergy
import Mathlib.Data.Fintype.Pigeonhole

/-! Simultaneous Dirichlet approximation concentrates any prescribed
short list of frequencies in a single comb, at a selectable step. -/
namespace Erdos142Ambient
open Finset Erdos142Arcs Erdos142Fourier Erdos142Window
variable {p : ℕ} [NeZero p]

def phaseBucket (B : ℕ) (hB : 0<B) (x : ZMod p) : Fin B :=
  ⟨B*x.val/p,(Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) hB)⟩

theorem ball_neg {r : ℕ} (x : ZMod p) : -x∈ball r ↔ x∈ball r := by
  by_cases he : x=0
  · simp [he]
  · have : NeZero x := ⟨he⟩
    simp only [ball,mem_filter,mem_univ,true_and,ZMod.val_neg_of_ne_zero]
    have hh := ZMod.val_lt x
    omega

theorem same_bucket_close {B : ℕ} {hB : 0<B} {a b : ZMod p}
    (he : phaseBucket B hB a=phaseBucket B hB b) :
    a-b∈ball (p/B) := by
  have hv : B*a.val/p = B*b.val/p := congrArg Fin.val he
  have h (u v : ZMod p) (hh : B*u.val/p=B*v.val/p) (hle : v.val≤u.val) :
      u-v∈ball (p/B) := by
    have ha := Nat.mod_add_div (B*u.val) p
    have hb := Nat.mod_add_div (B*v.val) p
    rw [hh] at ha
    have hr := Nat.mod_lt (B*u.val) (NeZero.pos p)
    apply mem_filter.mpr
    refine ⟨mem_univ _,Or.inl ?_⟩
    rw [ZMod.val_sub hle]
    apply (Nat.le_div_iff_mul_le hB).mpr
    rw [Nat.sub_mul,mul_comm u.val B,mul_comm v.val B]
    omega
  rcases le_total b.val a.val with hh|hh
  · exact h a b hv hh
  · have hx := (ball_neg (b-a)).mpr (h b a hv.symm hh)
    simpa only [neg_sub] using hx

theorem fit_box (B : ℕ) (hB : 0<B) (F : Finset (ZMod p)) :
    ∃ q : ℕ, 0<q ∧ q≤B^F.card ∧ ∀ j∈F, (q:ZMod p)*j∈ball (p/B) := by
  classical
  let K := B^F.card
  let boxes := fun (i : Fin (K+1)) (j : F) => phaseBucket B hB ((i.val:ZMod p)*j.val)
  have hcard : Fintype.card (F → Fin B) < Fintype.card (Fin (K+1)) := by simp [K]
  obtain ⟨a,b,hne,hh⟩ := Fintype.exists_ne_map_eq_of_card_lt boxes hcard
  have ordered (i j : Fin (K+1)) (hlt : i.val<j.val) (he : boxes i=boxes j) :
      ∃ q : ℕ, 0<q ∧ q≤B^F.card ∧ ∀ j∈F, (q:ZMod p)*j∈ball (p/B) := by
    refine ⟨j.val-i.val,by omega,?_,?_⟩
    · have := j.isLt; change j.val-i.val≤K; omega
    · intro t ht
      have hb := congrFun he (⟨t,ht⟩:F)
      have hd := same_bucket_close hb.symm
      rw [Nat.cast_sub hlt.le,sub_mul]; exact hd
  rcases lt_or_gt_of_ne (show a.val≠b.val from fun he => hne (Fin.ext he)) with h|h
  · exact ordered a b h hh
  · exact ordered b a h hh.symm

theorem fit_frequency_set (F : Finset (ZMod p)) :
    ∃ q : ℕ, 0<q ∧ q≤64^F.card ∧ F⊆phaseComb p q := by
  obtain ⟨q,hq,hsize,h⟩ := fit_box 64 (by decide) F
  exact ⟨q,hq,hsize,fun j hj => mem_filter.mpr ⟨mem_univ _,h j hj⟩⟩

/-- No preselected logarithmic-size family captures the whole spectrum
of a four-free set, regardless of the positions of its frequencies. -/
theorem four_free_beyond_any {S : Finset ℕ} {N : ℕ} (hp : p.Prime) (hS : S⊆Icc 1 N)
    (h4 : FourFree S) (hNp : 2*N<p) (F : Finset (ZMod p)) (hs : 100*64^F.card≤N) :
    (S.card:ℝ)/(32*p) ≤ ∑ j, ‖high F (balancedCoeff (standardCharacter p)
      (liftSet p S) (interval p N) (density S N)) j‖^2 := by
  obtain ⟨q,hq,hsize,hF⟩ := fit_frequency_set F
  apply (four_free_comb hp hS h4 hq ((Nat.mul_le_mul_left 100 hsize).trans hs) hNp).trans
  apply sum_le_sum
  intro j _
  by_cases hj : j∈F
  · simp [high,hj,hF hj]
  · by_cases hu : j∈phaseComb p q <;> simp [high,hj,hu]

end Erdos142Ambient
