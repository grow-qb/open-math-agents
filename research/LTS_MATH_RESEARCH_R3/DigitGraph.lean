import DigitMass
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.Energy

namespace LTS142.DigitBox
open Finset
open scoped Pointwise
variable {p : ℕ} [NeZero p]

def graphPoint (M : ℕ) (w : ℕ × ℕ) : ZMod p × ZMod p :=
  (place M w.1 w.2,2*(w.2:ZMod p))

def graph (p M t : ℕ) [NeZero p] : Finset (ZMod p × ZMod p) := (grid t).image (graphPoint M)

theorem graph_doubling (M t : ℕ) :
    ((graph p M t)+(graph p M t)).card≤(2*t)^2 := by
  have sub : (graph p M t)+(graph p M t)⊆graph p M (2*t) := by
    intro z hz; obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨⟨u,v⟩,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨r,s⟩,hs,rfl⟩ := mem_image.mp hy
    obtain ⟨hu,hv⟩ := mem_product.mp hv; obtain ⟨hr,hs⟩ := mem_product.mp hs
    simp only [mem_range] at hu hv hr hs
    apply mem_image.mpr
    refine ⟨(u+r,v+s),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,?_⟩
    apply Prod.ext
    · exact (place_add M u v r s).symm
    · change 2*((v+s:ℕ):ZMod p)=2*(v:ZMod p)+2*(s:ZMod p); push_cast; ring
  exact (card_le_card sub).trans (card_image_le.trans_eq (grid_size _))

theorem graph_energy (M t : ℕ) :
    (graph p M t).card^4≤(2*t)^2*addEnergy (graph p M t) (graph p M t) := by
  have h := le_card_add_mul_addEnergy (graph p M t) (graph p M t)
  have bd := Nat.mul_le_mul_right (addEnergy (graph p M t) (graph p M t)) (graph_doubling (p:=p) M t)
  nlinarith only [h,bd]

theorem line_intersection [Fact p.Prime] (hp : 2<p) (M t : ℕ) (ht : t≤p) (a b : ZMod p) :
    ((graph p M t).filter (fun w => w.2=a*w.1+b)).card≤t := by
  classical
  let S := (grid t).filter fun w => (graphPoint (p:=p) M w).2=a*(graphPoint M w).1+b
  have image : ((graph p M t).filter (fun w => w.2=a*w.1+b))=S.image (graphPoint M) := by
    ext z; simp only [S,graph,mem_filter,mem_image]; constructor
    · rintro ⟨⟨w,hw,rfl⟩,hz⟩; exact ⟨w,⟨hw,hz⟩,rfl⟩
    · rintro ⟨w,⟨hw,hz⟩,rfl⟩; exact ⟨⟨w,hw,rfl⟩,hz⟩
  rw [image]; apply card_image_le.trans
  have pack (f : ℕ × ℕ → ℕ) (inj : Set.InjOn f (S:Set (ℕ × ℕ))) (rangeOK : ∀ w∈S, f w∈range t) : S.card≤t := by
    rw [←card_image_of_injOn inj]; exact (card_le_card (image_subset_iff.mpr rangeOK)).trans_eq (card_range t)
  have rule {w : ℕ × ℕ} (hw : w∈S) : w.1<t ∧ w.2<t ∧
      2*(w.2:ZMod p)=a*((w.1:ZMod p)+(M:ZMod p)*(w.2:ZMod p))+b := by
    obtain ⟨hi,he⟩ := mem_filter.mp hw; obtain ⟨hu,hv⟩ := mem_product.mp hi
    exact ⟨mem_range.mp hu,mem_range.mp hv,by simpa only [graphPoint,place,Nat.cast_add,Nat.cast_mul] using he⟩
  by_cases ha : a=0
  · subst a
    apply pack Prod.fst _ (fun w hw => mem_range.mpr (rule hw).1)
    rintro ⟨u,v⟩ h ⟨r,s⟩ h' e; apply Prod.ext e
    have vr := rule h; have sr := rule h'
    have two : (2:ZMod p)≠0 := by intro ez; have z := small_cast_inj hp (show 0<p by omega) (show ((2:ℕ):ZMod p)=(0:ℕ) by simpa using ez); omega
    apply small_cast_inj (vr.2.1.trans_le ht) (sr.2.1.trans_le ht)
    apply mul_left_cancel₀ two
    simp only [zero_mul,zero_add] at vr sr
    exact vr.2.2.trans sr.2.2.symm
  · apply pack Prod.snd _ (fun w hw => mem_range.mpr (rule hw).2.1)
    rintro ⟨u,v⟩ h ⟨r,s⟩ h' e
    change v=s at e; subst s; refine Prod.ext ?_ rfl
    have vr := rule h; have sr := rule h'
    apply small_cast_inj (vr.1.trans_le ht) (sr.1.trans_le ht)
    have z := vr.2.2.symm.trans sr.2.2
    exact add_right_cancel (mul_left_cancel₀ ha (add_right_cancel z))

end LTS142.DigitBox
