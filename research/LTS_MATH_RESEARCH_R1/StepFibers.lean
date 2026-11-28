import AmbientAlternative
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Erdos142Ambient
open Finset Erdos142Window

def starts (S : Finset ℕ) (d : ℕ) := S.filter fun a => a+d∈S ∧ a+2*d∈S

/-- Positive strides use the index e−1 so that the domain is exactly range K. -/
def positiveFibers (S : Finset ℕ) (Q K : ℕ) :=
  (range K).sigma fun e => starts S (Q*(e+1))

def framePair (Q : ℕ) (t : (Σ _ : ℕ, ℕ) × Bool) : ℕ×ℕ :=
  let d := Q*(t.1.1+1)
  let x := t.1.2
  if t.2 then (x+2*d,x+d) else (x,x+d)

theorem framePair_injective {Q : ℕ} (hQ : 0<Q) : Function.Injective (framePair Q) := by
  rintro ⟨⟨e,x⟩,b⟩ ⟨⟨f,y⟩,c⟩ he
  have hd : 0<Q*(e+1) := by positivity
  have hf : 0<Q*(f+1) := by positivity
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  have hcancel : Q*(e+1)=Q*(f+1) → e=f := fun h => by
    have := Nat.eq_of_mul_eq_mul_left hQ h; omega
  cases b <;> cases c <;> change x+Q*(e+1)=y+Q*(f+1) at h₂
  · change x=y at h₁
    subst y
    have he' := hcancel (Nat.add_left_cancel h₂)
    subst f; rfl
  · change x=y+2*(Q*(f+1)) at h₁
    omega
  · change x+2*(Q*(e+1))=y at h₁
    omega
  · change x+2*(Q*(e+1))=y+2*(Q*(f+1)) at h₁
    have he' := hcancel (by omega)
    subst f
    have hxy := Nat.add_right_cancel h₂
    subst y; rfl

theorem shortPairs_eq_image (S : Finset ℕ) {Q B : ℕ} (hQ : 0<Q) (hB : 0<B) (N : ℕ) :
    shortPairs S Q B N = ((positiveFibers S Q (N/(B*Q))) ×ˢ (univ : Finset Bool)).image (framePair Q) := by
  ext z
  constructor
  · intro hz
    obtain ⟨hzS,hne,hdvd,hbound,c,hc,hmid⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hzS
    obtain ⟨t,ht⟩ := hdvd
    have hne₀ : (z.2:ℤ)-z.1≠0 := by omega
    have htz : t≠0 := by intro h; simp [h] at ht; contradiction
    have ht₀ := Int.natAbs_pos.mpr htz
    have hh : t.natAbs≤N/(B*Q) := by
      apply (Nat.le_div_iff_mul_le (Nat.mul_pos hB hQ)).mpr
      rw [ht,Int.natAbs_mul,Int.natAbs_natCast] at hbound
      nlinarith only [hbound]
    let e := t.natAbs-1
    have he : e+1=t.natAbs := by dsimp [e]; omega
    have he' : e<N/(B*Q) := by omega
    by_cases hpos : 0≤t
    · have hd : (Q*(e+1):ℕ) = z.2-z.1 := by
        rw [he]
        have hr : ((Q*t.natAbs:ℕ):ℤ)=(z.2:ℤ)-z.1 := by
          push_cast; rw [abs_of_nonneg hpos,← ht]
        omega
      have hxy : z.1+Q*(e+1)=z.2 := by
        have hn := mul_nonneg (Int.natCast_nonneg Q) hpos; omega
      have hxz : z.1+2*(Q*(e+1))=c := by omega
      apply mem_image.mpr
      refine ⟨(⟨e,z.1⟩,false),mem_product.mpr ⟨?_,mem_univ _⟩,?_⟩
      · exact mem_sigma.mpr ⟨mem_range.mpr he',mem_filter.mpr ⟨hx,by rwa [hxy],by rwa [hxz]⟩⟩
      · simp [framePair,hxy]
    · have hr : ((Q*(e+1):ℕ):ℤ) = (z.1:ℤ)-z.2 := by
        rw [he]; push_cast; rw [abs_of_neg (by omega),mul_neg,← ht]; omega
      have hxy : c+Q*(e+1)=z.2 := by omega
      have hxz : c+2*(Q*(e+1))=z.1 := by omega
      apply mem_image.mpr
      refine ⟨(⟨e,c⟩,true),mem_product.mpr ⟨?_,mem_univ _⟩,?_⟩
      · exact mem_sigma.mpr ⟨mem_range.mpr he',mem_filter.mpr ⟨hc,by rwa [hxy],by rwa [hxz]⟩⟩
      · simp [framePair,hxy,hxz]
  · rintro hz
    obtain ⟨⟨⟨e,x⟩,b⟩,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨he,hx⟩ := mem_sigma.mp (mem_product.mp hu).1
    obtain ⟨hx,hy,hz⟩ := mem_filter.mp hx
    have hstep : (e+1)*(B*Q)≤N :=
      (Nat.le_div_iff_mul_le (Nat.mul_pos hB hQ)).mp (show e+1≤N/(B*Q) from mem_range.mp he)
    let d := Q*(e+1)
    have hd : 0<d := by dsimp [d]; positivity
    have hcost : B*d≤N := by dsimp [d]; nlinarith only [hstep]
    have hdvd : (Q:ℤ)∣(d:ℤ) := by dsimp [d]; exact dvd_mul_right _ _
    cases b
    · change (x,x+d) ∈ shortPairs S Q B N
      apply mem_filter.mpr
      have hdiff : ((x+d:ℕ):ℤ)-x=d := by push_cast; ring
      refine ⟨mem_product.mpr ⟨hx,hy⟩,by dsimp; omega,?_,?_,x+2*d,hz,?_⟩
      · simpa only [hdiff] using hdvd
      · simpa only [hdiff,Int.natAbs_natCast] using hcost
      · dsimp; ring
    · change (x+2*d,x+d) ∈ shortPairs S Q B N
      apply mem_filter.mpr
      have hdiff : ((x+d:ℕ):ℤ)-(x+2*d:ℕ)= -(d:ℤ) := by push_cast; ring
      refine ⟨mem_product.mpr ⟨hz,hy⟩,by dsimp; omega,?_,?_,x,hx,?_⟩
      · simpa only [hdiff,dvd_neg] using hdvd
      · simpa only [hdiff,Int.natAbs_neg,Int.natAbs_natCast] using hcost
      · dsimp; ring

theorem shortPairs_card (S : Finset ℕ) {Q B : ℕ} (hQ : 0<Q) (hB : 0<B) (N : ℕ) :
    (shortPairs S Q B N).card = 2*∑ e ∈ range (N/(B*Q)), (starts S (Q*(e+1))).card := by
  rw [shortPairs_eq_image S hQ hB,card_image_of_injective _ (framePair_injective hQ),card_product]
  simp [positiveFibers,card_sigma,mul_comm]

end Erdos142Ambient
