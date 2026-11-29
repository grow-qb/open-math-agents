import ScalablePalette
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Log

namespace LTS142.Rulers

def paletteDepth (T : ℕ) := (Nat.log 2 T).sqrt+8

def squareOverhead (T : ℕ) : ℕ := 2^(138*(Nat.log 2 T).sqrt+1227)

theorem enough_labels (T : ℕ) :
    T*guardCount (paletteDepth T)≤highWidth (paletteDepth T) := by
  let n := paletteDepth T
  let L := Nat.log 2 T
  let s := L.sqrt
  have hT := Nat.lt_pow_succ_log_self (by decide : 1<2) T
  have hk := guard_count_bound n
  have hs := Nat.lt_succ_sqrt' L
  have he : L+1+(4*n+9)≤(n+1)*n := by
    change L+1+(4*(s+8)+9)≤(s+8+1)*(s+8)
    change L<(s+1)^2 at hs
    nlinarith only [hs,Nat.zero_le s]
  have hp := Nat.pow_le_pow_right (n:=2) (by decide) he
  have hm := Nat.mul_le_mul hT.le hk
  change T*guardCount n≤highWidth n
  rw [width_formula]
  rw [← pow_add] at hm
  exact (hm.trans hp).trans (by omega)

theorem rounded_grid_cost {T : ℕ} (hT : 0<T) :
    gridPeriod (paletteDepth T)≤T^2*squareOverhead T := by
  let L := Nat.log 2 T
  let s := L.sqrt
  have h := grid_period_bound (paletteDepth T)
  have hs : s^2≤L := Nat.sqrt_le' _
  have he : 2*(paletteDepth T)^2+106*(paletteDepth T)+251≤2*L+(138*s+1227) := by
    change 2*(s+8)^2+106*(s+8)+251≤2*L+(138*s+1227)
    nlinarith only [hs]
  have hp := h.trans (Nat.pow_le_pow_right (n:=2) (by decide) he)
  rw [pow_add (2:ℕ) (2*L),Nat.mul_comm 2 L,pow_mul] at hp
  exact hp.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hT.ne') 2))

/-- Asymptotically optimal modulus exponent for a four-free union of
disjoint complete restricted sum bases indexed by all T colors. -/
theorem near_square_cross_palette {T : ℕ} (hT : 0<T) :
    ∃ (P : ℕ) (R : Ruler P), 0<P ∧ P≤T^2*squareOverhead T ∧ CrossBasis R T := by
  let n := paletteDepth T
  obtain ⟨J,R,hcap,hR⟩ := grid_cross_palette n
  have hK : 0<guardCount n := by unfold guardCount; positivity
  have h := (enough_labels T).trans hcap
  have hJ : T≤J := Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_comm T] using h) hK
  refine ⟨gridPeriod n,R,?_,rounded_grid_cost hT,?_⟩
  · unfold gridPeriod prefixWidth highWidth; positivity
  · intro j k hj hj' hk hk' t
    exact hR j k hj (hj'.trans_le (by exact_mod_cast hJ)) hk (hk'.trans_le (by exact_mod_cast hJ)) t

theorem near_square_palette {T : ℕ} (hT : 0<T) :
    ∃ (P : ℕ) (R : Ruler P), 0<P ∧ P≤T^2*squareOverhead T ∧ Basis R T := by
  obtain ⟨P,R,hp,hsize,h⟩ := near_square_cross_palette hT
  exact ⟨P,R,hp,hsize,cross_diagonal h⟩

end LTS142.Rulers
