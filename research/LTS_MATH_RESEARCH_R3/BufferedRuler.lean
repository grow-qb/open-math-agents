import CenteredCoverage
import OfficialMinor

/-! A buffered copy of an integer three-free extremizer in a cyclic group.
Its size and its window of admissible differences are explicit. -/
namespace LTS142.Coverage
open Finset

def slot (w : ℕ) (a : ℕ × ℕ) : ℕ := 2*w*a.1+a.2

def mask (p w : ℕ) (D : Finset ℕ) : Finset (ZMod p) :=
  (D ×ˢ range w).image (fun a => (slot w a : ZMod p))

noncomputable def window (p w : ℕ) : Finset (ZMod p) :=
  (Icc (1-(w:ℤ)) ((w:ℤ)-1)).image (fun z : ℤ => (z:ZMod p))

theorem slot_bounds {M w : ℕ} {D : Finset ℕ} (hD : D⊆Icc 1 M)
    {a : ℕ × ℕ} (ha : a∈D ×ˢ range w) :
    2*w≤slot w a ∧ slot w a<2*w*M+w := by
  obtain ⟨hj,he⟩ := mem_product.mp ha
  obtain ⟨hl,hu⟩ := mem_Icc.mp (hD hj)
  have he' := mem_range.mp he
  unfold slot
  have h₁ := Nat.mul_le_mul_left (2*w) hl
  have h₂ := Nat.mul_le_mul_left (2*w) hu
  omega

theorem mask_card {p M w : ℕ} {D : Finset ℕ} (hD : D⊆Icc 1 M)
    (hM : 0<M) (hw : 0<w) (hp : 4*w*M≤p) :
    (mask p w D).card=D.card*w := by
  have hwm := Nat.mul_le_mul_left w hM
  have hwp : 2*w*M+w≤p := by nlinarith only [hwm,hp]
  unfold mask
  rw [card_image_of_injOn,card_product,card_range]
  intro a ha b hb hab
  have ha' := (slot_bounds hD ha).2
  have hb' := (slot_bounds hD hb).2
  have hp' : NeZero p := ⟨by nlinarith⟩
  have heq := congrArg ZMod.val hab
  change ((slot w a:ℕ):ZMod p).val=((slot w b:ℕ):ZMod p).val at heq
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at heq
  have h₁ := mem_range.mp (mem_product.mp ha).2
  have h₂ := mem_range.mp (mem_product.mp hb).2
  unfold slot at heq
  have eqj : a.1=b.1 := by
    by_contra! hh
    rcases lt_or_gt_of_ne hh with h|h
    · have hlt := Nat.mul_le_mul_left (2*w) (show a.1+1≤b.1 from h)
      nlinarith
    · have hlt := Nat.mul_le_mul_left (2*w) (show b.1+1≤a.1 from h)
      nlinarith
  apply Prod.ext eqj
  rw [eqj] at heq
  omega

theorem window_card (p w : ℕ) : (window p w).card≤2*w := by
  apply le_trans card_image_le
  rw [Int.card_Icc]
  omega

theorem three_midpoint {D : Finset ℕ} (hf : (D:Set ℕ).IsAPOfLengthFree (3:ℕ))
    {a b c : ℕ} (ha : a∈D) (hb : b∈D) (hc : c∈D) (he : a+c=2*b) : a=b := by
  by_contra! hne
  have ht := (Erdos142Ambient.official_free_iff _ 3 (by decide)).mp hf
  rcases lt_or_gt_of_ne hne with h|h
  · apply ht a (b-a) (by omega)
    intro i hi
    interval_cases i
    · simpa using ha
    · simpa [show a+(b-a)=b by omega] using hb
    · simpa [show a+2*(b-a)=c by omega] using hc
  · apply ht c (b-c) (by omega)
    intro i hi
    interval_cases i
    · simpa using hc
    · simpa [show c+(b-c)=b by omega] using hb
    · simpa [show c+2*(b-c)=a by omega] using ha

theorem buffered_confines {p M w : ℕ} {D : Finset ℕ} (hD : D⊆Icc 1 M)
    (hf : (D:Set ℕ).IsAPOfLengthFree (3:ℕ)) (hp : 4*w*M≤p) :
    confines (mask p w D) (window p w) := by
  intro x d h₀ h₁ h₂
  obtain ⟨a,ha,ea⟩ := mem_image.mp h₀
  obtain ⟨b,hb,eb⟩ := mem_image.mp h₁
  obtain ⟨c,hc,ec⟩ := mem_image.mp h₂
  have hzero : (((slot w a:ℤ)+(slot w c:ℤ)-2*(slot w b:ℤ):ℤ):ZMod p)=0 := by
    push_cast
    rw [ea,eb,ec]
    ring
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hzero
  have ha' := slot_bounds hD ha
  have hb' := slot_bounds hD hb
  have hc' := slot_bounds hD hc
  have hsmall : |(slot w a:ℤ)+(slot w c:ℤ)-2*(slot w b:ℤ)|<(p:ℤ) := by
    rw [abs_lt]
    have hscale : 2*(2*w*M)≤p := by nlinarith only [hp]
    constructor <;> omega
  have hzero' : (slot w a:ℤ)+(slot w c:ℤ)-2*(slot w b:ℤ)=0 := by
    by_contra hh
    exact hsmall.not_ge (Int.le_of_dvd (abs_pos.mpr hh) ((dvd_abs ..).mpr hdvd))
  have hraw : slot w a+slot w c=2*slot w b := by omega
  have h₁ := mem_range.mp (mem_product.mp ha).2
  have h₂ := mem_range.mp (mem_product.mp hb).2
  have h₃ := mem_range.mp (mem_product.mp hc).2
  unfold slot at hraw
  have he : a.1+c.1=2*b.1 := by
    by_contra! hh
    rcases lt_or_gt_of_ne hh with h|h
    · have hlt := Nat.mul_le_mul_left (2*w) (show a.1+c.1+1≤2*b.1 from h)
      nlinarith
    · have hlt := Nat.mul_le_mul_left (2*w) (show 2*b.1+1≤a.1+c.1 from h)
      nlinarith
  have hj := three_midpoint hf (mem_product.mp ha).1 (mem_product.mp hb).1 (mem_product.mp hc).1 he
  refine mem_image.mpr ⟨(b.2:ℤ)-a.2,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  have eqz : (slot w b:ℤ)-slot w a=(b.2:ℤ)-a.2 := by simp [slot,hj]
  rw [← eqz]
  push_cast
  rw [ea,eb]
  ring

end LTS142.Coverage
