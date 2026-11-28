import IntactBlock

namespace LTS142.Rulers
open Finset

def start (L i : ℕ) := 1+i*(L+1)
def block (L i : ℕ) := Icc (start L i) (start L i+L)

theorem block_index {L i x : ℕ} (hx : x∈block L i) : (x-1)/(L+1)=i := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hx
  dsimp [start] at hl hr
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
    rw [Nat.succ_mul]
    change (x - 1) < (i * (L + 1) + (L + 1))
    omega
  · apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    change i*(L+1)≤x-1
    omega

theorem blocks_disjoint {L i j : ℕ} (hn : i≠j) : Disjoint (block L i) (block L j) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact hn ((block_index hx).symm.trans (block_index hy))

/-- Even after arbitrary deletion, the intact blocks give a cubic total
lifetime certificate. S may be any superset of the surviving witnesses. -/
theorem robust_block_total {N B m q : ℕ} (hB : 0<B) (hm : 0<m)
    (hsize : (2*q+2)*(8*(B*m)+1)≤N)
    (A F S : Finset ℕ) (hF : F.card≤q) (hs : A \ F⊆S)
    (hA : ∀ x : ℕ, B≤x → x+B≤N → ∃ d : ℕ, 0<d ∧ d<B ∧ x-d∈A ∧ x+d∈A)
    (U : ℕ → ℝ) (hU : admissible S U) :
    ((q:ℝ)+1)*(m:ℝ)^3≤∑ x∈S, U x := by
  classical
  let L := 8*(B*m)
  let Q := 2*q+2
  let bad := F.image fun y => (y-1)/(L+1)
  let G := range Q \ bad
  have hcnt : q+1≤G.card := by
    have h₀ : bad.card≤F.card := card_image_le
    have h₁ := le_card_sdiff bad (range Q)
    simp only [card_range] at h₁
    change q+1≤(range Q \ bad).card
    dsimp [Q] at *
    omega
  let E (i : ℕ) := S ∩ block L i
  have each (i : ℕ) (hi : i∈G) : (m:ℝ)^3≤∑ x∈E i, U x := by
    have hi' : i<Q := mem_range.mp (mem_sdiff.mp hi).1
    have hgood := (mem_sdiff.mp hi).2
    have hbound : start L i+L≤N := by
      have hmul := Nat.mul_le_mul_right (L+1) (show i+1≤Q from hi')
      change Q*(L+1)≤N at hsize
      rw [Nat.succ_mul] at hmul
      dsimp [start]; omega
    have keep {z : ℕ} (ha : z∈A) (hz : z∈block L i) : z∈S := by
      apply hs
      refine mem_sdiff.mpr ⟨ha,?_⟩
      intro hf
      exact hgood (mem_image.mpr ⟨z,hf,block_index hz⟩)
    apply block_lifetime hB hm S U hU
    intro x hl hr
    change x+B≤start L i+L at hr
    obtain ⟨d,hd,hb,ha,hc⟩ := hA x (by omega) (by omega)
    refine ⟨d,hd,hb,keep ha (mem_Icc.mpr ⟨by omega,by omega⟩),
      keep hc (mem_Icc.mpr ⟨by omega,by omega⟩)⟩
  have dis : ∀ i∈G, ∀ j∈G, i≠j → Disjoint (E i) (E j) := by
    intro i _ j _ h
    exact (blocks_disjoint h).mono (inter_subset_right) (inter_subset_right)
  have hsub : G.biUnion E⊆S := by
    intro z hz
    obtain ⟨i,_,hz'⟩ := mem_biUnion.mp hz
    exact (mem_inter.mp hz').1
  have hsum := sum_le_sum_of_subset_of_nonneg (f:=U) hsub (fun x hx _ => hU.1 _ hx)
  rw [sum_biUnion dis] at hsum
  have hh : (q:ℝ)+1≤G.card := by exact_mod_cast hcnt
  calc
    _ ≤ (G.card:ℝ)*(m:ℝ)^3 := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = ∑ _i∈G, (m:ℝ)^3 := by simp
    _ ≤ _ := (sum_le_sum each).trans hsum

theorem interval_robust_lifetime (N : ℕ) :
    ∃ A⊆Icc 1 N, (A:Set ℕ).IsAPOfLengthFree (4:ℕ) ∧
      ∀ m q : ℕ, 0<m → (2*q+2)*(8*(radius N*m)+1)≤N →
      ∀ F S : Finset ℕ, F.card≤q → A \ F⊆S → ∀ U : ℕ → ℝ, admissible S U →
        ((q:ℝ)+1)*(m:ℝ)^3≤∑ x∈S, U x := by
  obtain ⟨A,hA,hfree,hcov⟩ := interval_local_basis N
  refine ⟨A,hA,hfree,?_⟩
  intro m q hm hsize F S hF hs U hU
  exact robust_block_total (by dsimp [radius]; positivity) hm hsize A F S hF hs hcov U hU

end LTS142.Rulers
