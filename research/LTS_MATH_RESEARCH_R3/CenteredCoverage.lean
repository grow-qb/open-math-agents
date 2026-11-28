import ProgressionBridge
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Pigeonhole

/-! A center-by-center strengthening of the buffered affine sampling
argument in archodev's Left to Solve note 217162. -/
namespace LTS142.Coverage
open Finset

def centeredSteps (A : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun d => x-d∈A ∧ x+d∈A

/-- Centers having no step in the dilated forbidden frequency window. -/
noncomputable def safe {p : ℕ} (A : Finset ℕ) (H : Finset (ZMod p)) (b : ZMod p) : Finset ℕ := by
  classical
  exact A.filter fun x => ∀ d∈centeredSteps A x, b*d∉H

/-- The possible common steps seen in any translated progression inside
the cyclic mask. Zero is included whenever the mask is nonempty. -/
def confines {p : ℕ} (S H : Finset (ZMod p)) : Prop :=
  ∀ x d : ZMod p, x∈S → x+d∈S → x+2*d∈S → d∈H

theorem fixed_multiplier {p : ℕ} [NeZero p] (A : Finset ℕ)
    (S H : Finset (ZMod p)) (hSH : confines S H) (b : ZMod p) :
    ∃ W⊆A, (W:Set ℕ).IsAPOfLengthFree (3:ℕ) ∧
      (safe A H b).card*S.card≤p*W.card := by
  classical
  let C := safe A H b
  let W (v : ZMod p) := C.filter fun x : ℕ => b*(x:ZMod p)+v∈S
  have hfree (v : ZMod p) : (W v:Set ℕ).IsAPOfLengthFree (3:ℕ) := by
    apply (Erdos142Ambient.official_free_iff _ 3 (by decide)).mpr
    intro a d hd hall
    have h₀ : a∈W v := by simpa using hall 0 (by decide)
    have h₁ : a+d∈W v := by simpa using hall 1 (by decide)
    have h₂ : a+2*d∈W v := hall 2 (by decide)
    obtain ⟨hc₀,hv₀⟩ := mem_filter.mp h₀
    obtain ⟨hc₁,hv₁⟩ := mem_filter.mp h₁
    obtain ⟨hc₂,hv₂⟩ := mem_filter.mp h₂
    have ha : a∈A := (mem_filter.mp hc₀).1
    have haz : a+2*d∈A := (mem_filter.mp hc₂).1
    have hstep : d∈centeredSteps A (a+d) := by
      apply mem_filter.mpr
      exact ⟨mem_Icc.mpr ⟨hd,by omega⟩,by simpa using ha,by simpa [two_mul,add_assoc] using haz⟩
    have hin : b*(d:ZMod p)∈H := by
      apply hSH (b*(a:ZMod p)+v) _ hv₀
      · convert hv₁ using 1 <;> push_cast <;> ring
      · convert hv₂ using 1 <;> push_cast <;> ring
    exact (mem_filter.mp hc₁).2 d hstep hin
  obtain ⟨v,_,hmax⟩ := (univ : Finset (ZMod p)).exists_max_image (fun v => (W v).card) univ_nonempty
  refine ⟨W v,fun x hx => (mem_filter.mp (mem_filter.mp hx).1).1,hfree v,?_⟩
  have hrow (x : ℕ) : (univ.filter fun v : ZMod p => b*x+v∈S).card=S.card := by
    let e := Equiv.addLeft (b*(x:ZMod p))
    have eq : (univ.filter fun v : ZMod p => b*x+v∈S)=S.map e.symm.toEmbedding := by
      ext v
      simp only [mem_filter,mem_univ,true_and,mem_map_equiv,Equiv.symm_symm]
      rfl
    rw [eq,card_map]
  have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s:=C) (t:=(univ : Finset (ZMod p))) (fun (x : ℕ) (v : ZMod p) => b*x+v∈S)
  simp only [bipartiteAbove,bipartiteBelow,hrow,sum_const,nsmul_eq_mul] at hsum
  have hcmp := sum_le_sum (s:=univ) fun z hz => hmax z hz
  change C.card*S.card≤p*(W v).card
  calc
    _ = ∑ z, (W z).card := hsum
    _ ≤ ∑ _z : ZMod p, (W v).card := hcmp
    _ = _ := by simp [ZMod.card]

/-- At a given center, only the union of the bad multiplier sets is lost.
This retains the positive part of the local degree bound. -/
theorem safe_multiplier_count {p N : ℕ} [Fact p.Prime] (hNp : N<p)
    (A : Finset ℕ) (hA : A⊆Icc 1 N) (H : Finset (ZMod p)) (x : ℕ) (hx : x∈A) :
    p-(centeredSteps A x).card*H.card ≤ (univ.filter fun b : ZMod p => x∈safe A H b).card := by
  classical
  let bad (d : ℕ) := univ.filter fun b : ZMod p => b*d∈H
  have one (d : ℕ) (hd : d∈centeredSteps A x) : (bad d).card=H.card := by
    have hd' := mem_Icc.mp (mem_filter.mp hd).1
    have hx' := (mem_Icc.mp (hA hx)).2
    have hdz : (d:ZMod p)≠0 := by
      rw [ne_eq,ZMod.natCast_eq_zero_iff]
      exact fun hh => (Nat.le_of_dvd hd'.1 hh).not_gt (by omega)
    let e := Equiv.mulRight₀ (d:ZMod p) hdz
    have heq : bad d=H.map e.symm.toEmbedding := by
      ext b
      simp only [bad,mem_filter,mem_univ,true_and,mem_map_equiv,Equiv.symm_symm]
      rfl
    rw [heq,card_map]
  let D := (centeredSteps A x).biUnion bad
  have hcard : D.card≤(centeredSteps A x).card*H.card := calc
    _ ≤ ∑ d∈centeredSteps A x, (bad d).card := card_biUnion_le
    _ = _ := by simp [sum_congr rfl one]
  have heq : (univ.filter fun b : ZMod p => x∈safe A H b)=univ \ D := by
    ext b; simp [safe,hx,D,bad]
  rw [heq,card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card]
  omega

/-- A degree-sensitive version holds without assuming that the average
number of progressions is representative of any individual vertex. -/
theorem degree_extraction {p N : ℕ} [Fact p.Prime] (hNp : N<p) (A : Finset ℕ)
    (hA : A⊆Icc 1 N) (S H : Finset (ZMod p)) (hc : confines S H) :
    ∃ W⊆A, (W:Set ℕ).IsAPOfLengthFree (3:ℕ) ∧
      (∑ x∈A, (p-(centeredSteps A x).card*H.card))*S.card≤p^2*W.card := by
  classical
  obtain ⟨b,_,hb⟩ := (univ : Finset (ZMod p)).exists_max_image (fun b => (safe A H b).card) univ_nonempty
  obtain ⟨W,hW,hf,hw⟩ := fixed_multiplier A S H hc b
  refine ⟨W,hW,hf,?_⟩
  have ht := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s:=A) (t:=(univ : Finset (ZMod p))) (fun (x : ℕ) (b : ZMod p) => x∈safe A H b)
  have sub (u : ZMod p) : safe A H u⊆A := filter_subset _ _
  have he (u : ZMod p) : (A.filter fun x => x∈safe A H u)=safe A H u := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr (sub u)]
  simp only [bipartiteAbove,bipartiteBelow,he] at ht
  have hs := sum_le_sum fun x hx => safe_multiplier_count hNp A hA H x hx
  have hu := sum_le_sum (s:=univ) fun u hu => hb u hu
  have hh : (∑ x∈A, (p-(centeredSteps A x).card*H.card))≤p*(safe A H b).card := by
    calc
      _ ≤ _ := hs
      _ = _ := ht
      _ ≤ _ := hu
      _ = _ := by simp [ZMod.card]
  calc
    _ ≤ (p*(safe A H b).card)*S.card := Nat.mul_le_mul_right _ hh
    _ = p*((safe A H b).card*S.card) := by ring
    _ ≤ p*(p*W.card) := Nat.mul_le_mul_left _ hw
    _ = _ := by ring

end LTS142.Coverage
