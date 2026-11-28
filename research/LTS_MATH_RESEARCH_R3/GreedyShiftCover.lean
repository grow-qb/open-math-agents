import CenteredCoverage
import Mathlib.Data.Nat.Log

/-! A translate cover of a finite interval by copies of an arbitrary
nonempty integer set. The proof halves the uncovered population in batches. -/
namespace LTS142.Translates
open Finset

theorem choose_shift {N : ℕ} (A E : Finset ℤ) (hA : A⊆Icc 0 (N:ℤ)) (hE : E⊆Icc 0 (N:ℤ)) :
    ∃ t : ℤ, A.card*E.card≤(2*N+1)*(A.filter fun x => x-t∈E).card := by
  classical
  let T := Icc (-(N:ℤ)) N
  have hn : T.Nonempty := ⟨0,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  obtain ⟨t,_,hmax⟩ := T.exists_max_image (fun v => (A.filter fun x => x-v∈E).card) hn
  refine ⟨t,?_⟩
  have row (x : ℤ) (hx : x∈A) : (T.filter fun v => x-v∈E).card=E.card := by
    have heq : (T.filter fun v => x-v∈E)=E.image (fun z => x-z) := by
      ext v
      constructor
      · intro h; exact mem_image.mpr ⟨x-v,(mem_filter.mp h).2,by omega⟩
      · intro h; obtain ⟨z,hz,rfl⟩ := mem_image.mp h
        have hx' := mem_Icc.mp (hA hx)
        have hz' := mem_Icc.mp (hE hz)
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by simpa using hz⟩
    rw [heq,card_image_of_injective _ (fun _ _ h => by omega)]
  have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s:=A) (t:=T) (fun (x v : ℤ) => x-v∈E)
  simp only [bipartiteAbove,bipartiteBelow] at hsum
  have h₁ := sum_congr rfl row
  have h₂ := sum_le_sum (s:=T) fun v hv => hmax v hv
  have hT : T.card=2*N+1 := by dsimp [T]; rw [Int.card_Icc]; omega
  calc
    _ = ∑ x∈A, (T.filter fun v => x-v∈E).card := by rw [h₁]; simp
    _ = _ := hsum
    _ ≤ _ := h₂
    _ = _ := by simp [hT]

noncomputable def shift {N : ℕ} (E : Finset ℤ) (hE : E⊆Icc 0 (N:ℤ))
    (A : Finset ℤ) : ℤ :=
  if h : A⊆Icc 0 (N:ℤ) then (choose_shift A E h hE).choose else 0

noncomputable def rest {N : ℕ} (E : Finset ℤ) (hE : E⊆Icc 0 (N:ℤ)) : ℕ → Finset ℤ
  | 0 => Icc 0 N
  | i+1 => (rest E hE i).filter fun x => x-shift E hE (rest E hE i)∉E

theorem rest_antitone {N : ℕ} (E : Finset ℤ) (hE : E⊆Icc 0 (N:ℤ)) :
    Antitone (rest E hE) := by
  apply antitone_nat_of_succ_le
  intro i
  exact filter_subset _ _

theorem rest_step {N b : ℕ} (E : Finset ℤ) (hE : E⊆Icc 0 (N:ℤ))
    (he : 0<E.card) (hb : 2*N+1≤b*E.card) (i : ℕ) :
    (rest E hE i).card≤b*((rest E hE i).card-(rest E hE (i+1)).card) := by
  let A := rest E hE i
  have hA : A⊆Icc 0 (N:ℤ) := rest_antitone E hE (Nat.zero_le i)
  have hs := (choose_shift A E hA hE).choose_spec
  let t := shift E hE A
  have hchoose : t=(choose_shift A E hA hE).choose := by simp [t,shift,hA]
  rw [← hchoose] at hs
  let c := (A.filter fun x => x-t∈E).card
  have hcount : c+(rest E hE (i+1)).card=A.card := A.card_filter_add_card_filter_not (fun x => x-t∈E)
  change A.card≤b*(A.card-(rest E hE (i+1)).card)
  rw [show A.card-(rest E hE (i+1)).card=c by omega]
  change A.card*E.card≤(2*N+1)*c at hs
  have ht := hs.trans (Nat.mul_le_mul_right c hb)
  apply Nat.le_of_mul_le_mul_right _ he
  simpa only [mul_assoc,mul_comm,mul_left_comm] using ht

theorem rest_halves {N b : ℕ} (E : Finset ℤ) (hE : E⊆Icc 0 (N:ℤ))
    (he : 0<E.card) (hb : 2*N+1≤b*E.card) (a : ℕ) :
    2*(rest E hE (a+b)).card≤(rest E hE a).card := by
  let s (i : ℕ) := (rest E hE i).card
  have mono : Antitone s := fun _ _ h => card_le_card (rest_antitone E hE h)
  have budget (i : ℕ) (hi : i≤b) : i*s (a+b)+b*s (a+i)≤b*s a := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' := ih (by omega)
      have step := rest_step E hE he hb (a+i)
      change s (a+i)≤b*(s (a+i)-s (a+i+1)) at step
      have hdec := mono (show a+i≤a+i+1 by omega)
      have hcur := mono (show a+i≤a+b by omega)
      have hdiff := congrArg (fun u => b*u) (Nat.sub_add_cancel hdec)
      have ht : s (a+i)+b*s (a+i+1)≤b*s (a+i) := by nlinarith only [step,hdiff]
      change (i+1)*s (a+b)+b*s (a+i+1)≤_
      nlinarith only [hi',ht,hcur]
  have hh := budget b le_rfl
  have bp : 0<b := by
    by_contra! h
    have e : b=0 := by omega
    rw [e,zero_mul] at hb
    omega
  apply Nat.le_of_mul_le_mul_left _ bp
  change b*(2*s (a+b))≤b*s a
  nlinarith only [hh]

theorem rest_empty {N b : ℕ} (E : Finset ℤ) (hE : E⊆Icc 0 (N:ℤ))
    (he : 0<E.card) (hb : 2*N+1≤b*E.card) :
    rest E hE ((Nat.log 2 (N+1)+1)*b)=∅ := by
  let s (i : ℕ) := (rest E hE i).card
  have hh (k : ℕ) : 2^k*s (k*b)≤N+1 := by
    induction k with
    | zero => simp only [pow_zero,Nat.zero_mul,one_mul,s,rest,Int.card_Icc]; omega
    | succ k ih =>
      have ht := rest_halves E hE he hb (k*b)
      change 2*s (k*b+b)≤s (k*b) at ht
      rw [Nat.succ_mul,pow_succ]
      nlinarith only [Nat.mul_le_mul_left (2^k) ht,ih]
  apply card_eq_zero.mp
  have hend := Nat.lt_pow_succ_log_self (by decide : 1<2) (N+1)
  have hbound := hh (Nat.log 2 (N+1)+1)
  by_contra! h
  have hpos : 1≤s ((Nat.log 2 (N+1)+1)*b) := by change 1≤(rest ..).card; omega
  have ht := Nat.mul_le_mul_left (2^(Nat.log 2 (N+1)+1)) hpos
  omega

theorem covered_before {N : ℕ} (E : Finset ℤ) (hE : E⊆Icc 0 (N:ℤ))
    (k : ℕ) {x : ℤ} (hx : x∈Icc 0 (N:ℤ)) (hm : x∉rest E hE k) :
    ∃ i<k, x-shift E hE (rest E hE i)∈E := by
  induction k with
  | zero => exact False.elim (hm hx)
  | succ k ih =>
    by_cases old : x∈rest E hE k
    · exact ⟨k,by omega,by by_contra hh; exact hm (mem_filter.mpr ⟨old,hh⟩)⟩
    · obtain ⟨i,hi,h⟩ := ih old; exact ⟨i,by omega,h⟩

end LTS142.Translates
