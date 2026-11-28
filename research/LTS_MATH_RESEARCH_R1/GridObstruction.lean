import GridPalette
import RestrictedPacking

namespace Erdos142Ambient
open Finset Erdos142Window

/-- Removing all short divisible triples leaves a set to which the
integer palette applies, even when long unrestricted triples remain. -/
theorem grid_residue_bound {T : Finset ℕ} {N Q B : ℕ} (hT : T⊆Icc 1 N)
    (hQ : 0<Q) (hB : 0<B) (hclean : shortPairs T Q B N=∅) :
    T.card*rothNumberNat (Q*B)≤4*(Q*B)*rothNumberNat N := by
  obtain ⟨U,hU,hfree,hsize⟩ := grid_extract hT hQ hB hclean
  have hb := hfree.le_addRothNumber (hU.trans hT)
  have he : Icc 1 N=Ico 1 (N+1) := by ext n; simp
  rw [he,addRothNumber_Ico] at hb
  simpa only [Nat.add_sub_cancel] using hsize.trans (Nat.mul_le_mul_left _ hb)

/-- A hypothetical violation of the exponent 2/3 comparison requires
every vertex set hitting all admissible triples to remove over half of S. -/
theorem restricted_deletion_obstruction {S T : Finset ℕ} {N Q B : ℕ}
    (hS : S⊆Icc 1 N) (hT : T⊆S) (hQ : 0<Q) (hB : 0<B)
    (hclean : shortPairs T Q B N=∅)
    (budget : (8*(Q*B))^2*S.card ≤ N*(rothNumberNat (Q*B))^2)
    (bad : N*(rothNumberNat N)^2 < S.card^3) : 2*T.card<S.card := by
  let m := Q*B
  have hm : 0<m := Nat.mul_pos hQ hB
  by_contra! h
  have hc := grid_residue_bound (hT.trans hS) hQ hB hclean
  have hsm : S.card*rothNumberNat m ≤ 8*m*rothNumberNat N := by
    calc
      _ ≤ 2*T.card*rothNumberNat m := Nat.mul_le_mul_right _ h
      _ = 2*(T.card*rothNumberNat m) := by ring
      _ ≤ 2*(4*m*rothNumberNat N) := Nat.mul_le_mul_left 2 hc
      _ = _ := by ring
  have sq := Nat.pow_le_pow_left hsm 2
  have aux := Nat.mul_le_mul_right (S.card^2) budget
  have aux₂ := Nat.mul_le_mul_left N sq
  have ht : (8*m)^2*S.card^3 ≤ (8*m)^2*(N*(rothNumberNat N)^2) := by
    calc
      _ = ((8*m)^2*S.card)*S.card^2 := by ring
      _ ≤ (N*(rothNumberNat m)^2)*S.card^2 := aux
      _ = N*(S.card*rothNumberNat m)^2 := by ring
      _ ≤ N*(8*m*rothNumberNat N)^2 := aux₂
      _ = _ := by ring
  exact bad.not_ge (Nat.le_of_mul_le_mul_left ht (by positivity))

theorem restricted_linear_matching {S : Finset ℕ} {N Q B : ℕ}
    (hS : S⊆Icc 1 N) (hQ : 0<Q) (hB : 0<B)
    (budget : (8*(Q*B))^2*S.card ≤ N*(rothNumberNat (Q*B))^2)
    (bad : N*(rothNumberNat N)^2 < S.card^3) :
    ∃ P⊆positiveFibers S Q (N/(B*Q)), packing Q P ∧ S.card<6*P.card := by
  obtain ⟨P,hP,dis,hclean,hcard⟩ := packing_residue S hQ hB N
  refine ⟨P,hP,dis,?_⟩
  have h := restricted_deletion_obstruction hS sdiff_subset hQ hB hclean budget bad
  have hs : S⊆(S\covered Q P)∪covered Q P := by
    intro x hx
    by_cases hc : x∈covered Q P
    · exact mem_union_right _ hc
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hc⟩)
  have hu := (card_le_card hs).trans (card_union_le ..)
  omega

end Erdos142Ambient
