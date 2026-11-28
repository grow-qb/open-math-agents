import StepFibers
import RobustAlternative
import Mathlib.Data.Finset.Max

namespace Erdos142Ambient
open Finset Erdos142Window

abbrev FrameIndex := Σ _ : ℕ, ℕ

def vertices (Q : ℕ) (z : FrameIndex) : Finset ℕ :=
  let d := Q*(z.1+1)
  {z.2,z.2+d,z.2+2*d}

def packing (Q : ℕ) (P : Finset FrameIndex) : Prop :=
  ∀ a∈P, ∀ b∈P, a≠b → Disjoint (vertices Q a) (vertices Q b)

def covered (Q : ℕ) (P : Finset FrameIndex) := P.biUnion (vertices Q)

theorem fiber_iff {S : Finset ℕ} {Q K : ℕ} (a : FrameIndex) :
    a∈positiveFibers S Q K ↔ a.1<K ∧ vertices Q a⊆S := by
  rw [positiveFibers,mem_sigma,mem_range]
  simp [vertices,starts,insert_subset_iff]

theorem packing_residue (S : Finset ℕ) {Q B : ℕ} (hQ : 0<Q) (hB : 0<B) (N : ℕ) :
    ∃ P⊆positiveFibers S Q (N/(B*Q)), packing Q P ∧
      shortPairs (S\covered Q P) Q B N=∅ ∧ (covered Q P).card≤3*P.card := by
  classical
  let F := positiveFibers S Q (N/(B*Q))
  let C := F.powerset.filter (packing Q)
  have hne : C.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [packing]⟩⟩
  obtain ⟨P,hP,hmax⟩ := exists_max_image C Finset.card hne
  obtain ⟨hPF,hpk⟩ := mem_filter.mp hP
  have hsub := mem_powerset.mp hPF
  refine ⟨P,hsub,hpk,?_,?_⟩
  · have hem : positiveFibers (S\covered Q P) Q (N/(B*Q))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨he,hvs⟩ := (fiber_iff a).mp ha
      have hmem : a∈F := (fiber_iff a).mpr ⟨he,hvs.trans sdiff_subset⟩
      have haP : a∉P := by
        intro h
        have hv : a.2∈vertices Q a := by simp [vertices]
        exact (mem_sdiff.mp (hvs hv)).2 (mem_biUnion.mpr ⟨a,h,hv⟩)
      have hsep (b) (hb : b∈P) : Disjoint (vertices Q a) (vertices Q b) := by
        apply disjoint_left.mpr
        intro x hx hy
        exact (mem_sdiff.mp (hvs hx)).2 (mem_biUnion.mpr ⟨b,hb,hy⟩)
      have hvalid : packing Q (insert a P) := by
        intro x hx y hy hxy
        by_cases hx' : x=a
        · subst x
          exact hsep y ((mem_insert.mp hy).resolve_left hxy.symm)
        · have hxp := (mem_insert.mp hx).resolve_left hx'
          by_cases hy' : y=a
          · subst y; exact (hsep x hxp).symm
          · exact hpk x hxp y ((mem_insert.mp hy).resolve_left hy') hxy
      have hle := hmax (insert a P) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hmem hsub),hvalid⟩)
      rw [card_insert_of_notMem haP] at hle
      omega
    rw [shortPairs_eq_image _ hQ hB,hem]; simp
  · apply (card_biUnion_le_card_mul P (vertices Q) 3 (fun z _ => (card_le_three : (vertices Q z).card≤3))).trans
    exact (Nat.mul_comm _ _).le

/-- A matching alternative for every set. Unlike the fixed-step
four-free corollary, triples in this packing may have different steps. -/
theorem packing_alternative (S : Finset ℕ) (N D : ℕ) (hS : S⊆Icc 1 N) (hD : 2≤D)
    (hsize : 4*10^13*(loss D:ℝ) ≤ (density S N)^2*N) :
    (∃ P⊆positiveFibers S (stride D) (N/((10^9*D^9)*stride D)), packing (stride D) P ∧
      (density S N)^2*N/(48*10^14*(loss D:ℝ)) ≤ (P.card:ℝ)) ∨
    ∀ p (hp : p.Prime), 2*N<p → p<4*N →
      witness S N D p hp (density S N) ((density S N)^2/(8*10^14*(loss D:ℝ))) := by
  let Q := stride D
  let L := loss D
  have hL : 0<(L:ℝ) := by exact_mod_cast Nat.mul_pos (stride_pos D) (pow_pos (by omega : 0<D) 9)
  obtain ⟨P,hP,hpk,hem,hcov⟩ := packing_residue S (stride_pos D)
    (show 0<10^9*D^9 by positivity) N
  by_cases hh : (density S N)^2*N/(48*10^14*(L:ℝ)) ≤ (P.card:ℝ)
  · exact Or.inl ⟨P,hP,hpk,hh⟩
  right
  apply witness_of_small_cover hS (sdiff_subset (t:=covered Q P)) hD hsize hem
  have hrem : S\(S\covered Q P)⊆covered Q P := by
    intro t ht
    by_contra hc
    exact (mem_sdiff.mp ht).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp ht).1,hc⟩)
  have hd : ((S\(S\covered Q P)).card:ℝ) ≤ 3*(P.card:ℝ) := by
    exact_mod_cast (card_le_card hrem).trans hcov
  apply hd.trans
  have hz := (lt_div_iff₀ (show (0:ℝ)<48*10^14*L by positivity)).mp (lt_of_not_ge hh)
  apply (le_div_iff₀ (show (0:ℝ)<16*10^14*L by positivity)).mpr
  nlinarith only [hz]

end Erdos142Ambient
