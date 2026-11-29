import TranslateAverage

namespace LTS142.Planting
open Finset

/-- A single deletion set prohibits every mixed progression, simultaneously
for every subpattern and every length between three and the chosen cutoff. -/
theorem pure_progression {k l t a d : ℕ} (hl : 3≤l) (hk : l≤k)
    (A P Q : Finset ℕ) (hq : Q⊆P)
    (hall : ∀ i : Fin l, a+i.val*d∈clean k A P t ∪ Q.image (fun x => t+x)) :
    (∀ i : Fin l, a+i.val*d∈clean k A P t) ∨ (∀ i : Fin l, a+i.val*d∈Q.image (fun x => t+x)) := by
  classical
  let val (i : Fin l) := a+i.val*d
  let B := clean k A P t
  let H := Q.image (fun x => t+x)
  have split (i : Fin l) : val i∈B ∨ val i∈H := mem_union.mp (hall i)
  have calc3 (i j z : Fin l) (ne : i≠j) :
      complete (val i) (val j) (i.castLE hk,j.castLE hk,z.castLE hk)=(val z:ℤ) := by
    have diff : i.castLE hk≠j.castLE hk := by intro e; exact ne (Fin.ext (congrArg (fun q : Fin k => q.val) e))
    simpa [val] using completes (a:ℤ) (d:ℤ) (i.castLE hk) (j.castLE hk) (z.castLE hk) diff
  have mixOld (i j z : Fin l) (ne : i≠j) (hi : val i∈B) (hj : val j∈B) (hz : val z∈H) : False := by
    obtain ⟨c,hc,ec⟩ := mem_image.mp hz
    have eq := calc3 i j z ne; rw [←ec] at eq; push_cast at eq
    exact (clean_iff.mp hi).2 (hit_two_old (clean_iff.mp hi).1 (clean_iff.mp hj).1 (hq hc) _ eq)
  have mixNew (i j z : Fin l) (ne : i≠j) (hi : val i∈H) (hj : val j∈H) (hz : val z∈B) : False := by
    obtain ⟨c,hc,ec⟩ := mem_image.mp hi
    obtain ⟨e,he,ee⟩ := mem_image.mp hj
    have eq := calc3 i j z ne; rw [←ec,←ee] at eq; push_cast at eq
    exact (clean_iff.mp hz).2 (hit_two_new (clean_iff.mp hz).1 (hq hc) (hq he) _ eq)
  change (∀ i, val i∈B) ∨ (∀ i, val i∈H)
  by_contra! no
  obtain ⟨⟨j,hj⟩,⟨i,hi⟩⟩ := no
  have jin := (split j).resolve_left hj
  have iin := (split i).resolve_right hi
  obtain ⟨z,zi,zj⟩ := third_index hl i j
  rcases split z with old|fresh
  · exact mixOld i z j zi.symm iin old jin
  · exact mixNew j z i zj.symm jin fresh iin

theorem planted_free {k l t : ℕ} (hl : 3≤l) (hk : l≤k)
    (A P Q : Finset ℕ) (hq : Q⊆P)
    (old : ((clean k A P t):Set ℕ).IsAPOfLengthFree l) :
    ((clean k A P t∪Q.image (fun x => t+x):Finset ℕ):Set ℕ).IsAPOfLengthFree l ↔
      (Q:Set ℕ).IsAPOfLengthFree l := by
  classical
  constructor
  · intro free; apply (Erdos142Ambient.official_free_iff _ l (by omega)).mpr
    intro a d hd h
    apply (Erdos142Ambient.official_free_iff _ l (by omega)).mp free (t+a) d hd
    intro i hi; exact mem_union_right _ (mem_image.mpr ⟨a+i*d,h i hi,by omega⟩)
  · intro fresh; apply (Erdos142Ambient.official_free_iff _ l (by omega)).mpr
    intro a d hd h
    rcases pure_progression hl hk A P Q hq (fun i => h i.val i.isLt) with left|right
    · exact (Erdos142Ambient.official_free_iff _ l (by omega)).mp old a d hd (fun i hi => left ⟨i,hi⟩)
    · have first := right ⟨0,by omega⟩
      obtain ⟨b,hb,eb⟩ := mem_image.mp first
      change t+b=a+0*d at eb
      apply (Erdos142Ambient.official_free_iff _ l (by omega)).mp fresh b d hd
      intro i hi; obtain ⟨c,hc,ec⟩ := mem_image.mp (right ⟨i,hi⟩)
      change t+c=a+i*d at ec
      rwa [show b+i*d=c by omega]

end LTS142.Planting
