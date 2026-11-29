import TranslatePurity

namespace LTS142.Planting
open Finset

/-- Arbitrary translated subpatterns keep precisely their own progression
constraints. The same shift, deletion set, and interval work for all of them. -/
theorem same_interval {N L : ℕ} (hL : L≤N) (k : ℕ) (A P : Finset ℕ)
    (ha : A⊆Icc 1 N) (hp : P⊆Icc 1 L) :
    ∃ (t : ℕ) (B : Finset ℕ), t≤N-L ∧ B⊆A ∧
      (N-L+1)*(A.card-B.card)≤A.card*P.card*(1+k^3*(A.card+P.card)) ∧
      Disjoint B (P.image (fun x => t+x)) ∧
      B∪P.image (fun x => t+x)⊆Icc 1 N ∧
      ∀ (Q : Finset ℕ), Q⊆P → ∀ l : ℕ, 3≤l → l≤k →
        (((B∪Q.image (fun x => t+x):Finset ℕ):Set ℕ).IsAPOfLengthFree l ↔
          (B:Set ℕ).IsAPOfLengthFree l ∧ (Q:Set ℕ).IsAPOfLengthFree l) := by
  classical
  obtain ⟨t,ht,damage⟩ := low_damage_shift k (W:=N-L+1) (by omega) A P
  let B := clean k A P t
  have sub : B⊆A := fun _ hx => (clean_iff.mp hx).1
  refine ⟨t,B,by omega,sub,damage,clean_disjoint A P,?_,?_⟩
  · intro y hy; rcases mem_union.mp hy with h|h
    · exact ha (sub h)
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨lo,hi⟩ := mem_Icc.mp (hp hx); exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro Q hq l hl hk
    constructor
    · intro all
      have fb : (B:Set ℕ).IsAPOfLengthFree l := fun s hs h => all s
        (fun x hx => mem_union_left _ (hs hx)) h
      exact ⟨fb,(planted_free hl hk A P Q hq fb).mp all⟩
    · rintro ⟨fb,fq⟩; exact (planted_free hl hk A P Q hq fb).mpr fq

/-- At least 1−1/K of any given old set survives a prescribed pattern
whenever its density and the pattern size satisfy the explicit finite bound. -/
theorem retention {a b N L k s K : ℕ} (hN : 0<N) (hL : 2*L≤N)
    (weak : (N-L+1)*(a-b)≤a*s*(1+k^3*(a+s)))
    (room : 2*K*s*(1+k^3*(a+s))≤N) : K*(a-b)≤a := by
  have one := Nat.mul_le_mul_right (a-b) (show N≤2*(N-L+1) by omega)
  have two := Nat.mul_le_mul_left (2*K) weak
  have three := Nat.mul_le_mul_left a room
  apply Nat.le_of_mul_le_mul_left _ hN
  calc
    N*(K*(a-b)) = K*(N*(a-b)) := by ring
    _ ≤ K*(2*(N-L+1)*(a-b)) := Nat.mul_le_mul_left K one
    _ = 2*K*((N-L+1)*(a-b)) := by ring
    _ ≤ 2*K*(a*s*(1+k^3*(a+s))) := two
    _ = a*(2*K*s*(1+k^3*(a+s))) := by ring
    _ ≤ a*N := three
    _ = N*a := by ring

end LTS142.Planting
