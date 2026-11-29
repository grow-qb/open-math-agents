import ExtremalSubadd
namespace LTS142.Charts
open Finset LTS142.Gap LTS142.Rulers

def band (A : Finset ℕ) (Q M j : ℕ) := (range M).filter (fun u => Q*u+j+1∈A)

theorem tile_sum (f : ℕ → ℕ) (Q M : ℕ) :
    (∑ n∈range (Q*M), f n)=∑ u∈range M, ∑ j∈range Q, f (Q*u+j) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.mul_succ,sum_range_add,sum_range_succ,ih]

theorem band_total {Q M : ℕ} (A : Finset ℕ) (ha : A⊆Icc 1 (Q*M)) :
    (∑ j : Fin Q, (band A Q M j).card)=A.card := by
  let f (n : ℕ) := if n+1∈A then 1 else 0
  have num : (∑ n∈range (Q*M), f n)=A.card := by
    let B := (range (Q*M)).filter (fun n => n+1∈A)
    have eq : B.image (fun n => n+1)=A := by
      ext x; constructor
      · intro h; obtain ⟨n,hn,rfl⟩:=mem_image.mp h; exact (mem_filter.mp hn).2
      · intro hx; obtain ⟨lo,hi⟩:=mem_Icc.mp (ha hx)
        exact mem_image.mpr ⟨x-1,mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel lo]⟩,Nat.sub_add_cancel lo⟩
    rw [←eq,card_image_of_injective _ (by intro x y e; exact Nat.add_right_cancel e)]
    exact (card_filter _ _).symm
  rw [←num,tile_sum,sum_comm,Finset.sum_fin_eq_sum_range]
  apply sum_congr rfl; intro j hj
  simp only [band,card_filter,f,dif_pos (mem_range.mp hj),Fin.val_mk,ite_true,if_pos (mem_range.mp hj)]

theorem band_free {k Q M : ℕ} (hk : 2≤k) (hQ : 0<Q) {A : Finset ℕ}
    (hf : (A:Set ℕ).IsAPOfLengthFree k) (j : ℕ) :
    ∀ u d : ℕ, 0<d → ¬∀ i<k, u+i*d∈band A Q M j := by
  intro u d hd all
  apply (Erdos142Ambient.official_free_iff A k hk).mp hf (Q*u+j+1) (Q*d) (Nat.mul_pos hQ hd)
  intro i hi; have hit := (mem_filter.mp (all i hi)).2
  rw [show Q*u+j+1+i*(Q*d)=Q*(u+i*d)+j+1 by ring]; exact hit

theorem band_cap {k Q M : ℕ} (hk : 2≤k) (hQ : 0<Q) {A : Finset ℕ} (hf : (A:Set ℕ).IsAPOfLengthFree k) (j : ℕ) :
    (band A Q M j).card≤extrem k M := by
  let B := band A Q M j
  let C := B.image (fun u => u+1)
  have sub : C⊆Icc 1 M := by
    intro x hx; obtain ⟨u,hu,rfl⟩:=mem_image.mp hx; have l := mem_range.mp (mem_filter.mp hu).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have free : (C:Set ℕ).IsAPOfLengthFree k := by
    apply (Erdos142Ambient.official_free_iff C k hk).mpr
    intro a d hd all
    have pos := (mem_Icc.mp (sub (by simpa using all 0 (by omega)))).1
    apply band_free hk hQ hf j (a-1) d hd
    intro i hi; obtain ⟨u,hu,eq⟩ := mem_image.mp (all i hi)
    exact (show a-1+i*d=u by omega) ▸ hu
  have n : C.card=B.card := card_image_of_injective _ (by intro x y e; exact Nat.add_right_cancel e)
  exact n ▸ length_cap sub free
end LTS142.Charts
