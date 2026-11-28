import FiniteSpectrum
import ArcCard

/-! Quantitative variation on a common stride for the prescribed major arcs. -/
namespace Erdos142Fourier
open Finset Erdos142Arcs
open scoped ComplexConjugate
variable {p : ℕ} [NeZero p] (χ : Character p)

theorem char_nat_variation (t : ZMod p) (n : ℕ) :
    ‖χ.val ((n:ZMod p)*t)-1‖ ≤ n*‖χ.val t-1‖ := by
  induction n with
  | zero => simp [χ.zero]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,χ.add]
    have h : χ.val ((n:ZMod p)*t)*χ.val t-1 =
        χ.val ((n:ZMod p)*t)*(χ.val t-1)+(χ.val ((n:ZMod p)*t)-1) := by ring
    rw [h, Nat.cast_succ]
    calc
      _ ≤ ‖χ.val ((n:ZMod p)*t)*(χ.val t-1)‖ + ‖χ.val ((n:ZMod p)*t)-1‖ := norm_add_le _ _
      _ ≤ _ := by rw [Complex.norm_mul,χ.norm_one,one_mul]; linarith

theorem char_neg_distance (t : ZMod p) : ‖χ.val (-t)-1‖ = ‖χ.val t-1‖ := by
  rw [← χ.conj_neg]
  have h : conj (χ.val t)-1 = conj (χ.val t-1) := by simp
  rw [h,Complex.norm_conj]

theorem char_int_variation (t : ZMod p) (n : ℤ) :
    ‖χ.val ((n:ZMod p)*t)-1‖ ≤ (n.natAbs:ℝ)*‖χ.val t-1‖ := by
  cases n with
  | ofNat a => simpa using char_nat_variation χ t a
  | negSucc a =>
    have he : Int.negSucc a = -((a+1:ℕ):ℤ) := by omega
    rw [he, Int.cast_neg, Int.cast_natCast, neg_mul, char_neg_distance, Int.natAbs_neg,
      Int.natAbs_natCast]
    exact char_nat_variation χ t (a+1)

theorem char_difference (u v : ZMod p) : ‖χ.val u-χ.val v‖ = ‖χ.val (u-v)-1‖ := by
  have h : χ.val u - χ.val v = (χ.val (u-v)-1)*χ.val v := by
    rw [sub_mul,one_mul,← χ.add,sub_add_cancel]
  rw [h,Complex.norm_mul,χ.norm_one,mul_one]

theorem ball_variation {r : ℕ} {x : ZMod p} (hx : x ∈ ball r) :
    ‖χ.val x-1‖ ≤ (r:ℝ)*‖χ.val 1-1‖ := by
  rcases (mem_filter.mp hx).2 with h|h
  · have h₁ := char_nat_variation χ (1:ZMod p) x.val
    simp only [mul_one,ZMod.natCast_zmod_val] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (norm_nonneg _))
  · have h₁ := char_nat_variation χ (1:ZMod p) (p-x.val)
    rw [Nat.cast_sub (ZMod.val_lt x).le, ZMod.natCast_self, ZMod.natCast_zmod_val,
      zero_sub,mul_one,char_neg_distance] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (norm_nonneg _))

theorem major_generator {D m₀ Q : ℕ} (hm : 0<m₀)
    (hQ : ∀ d, 1≤d → d≤D → d ∣ Q)
    (hgen : ‖χ.val 1 - 1‖ ≤ 16/(p:ℝ)) {ξ : ZMod p} (hξ : ξ ∈ modes D m₀) :
    ‖χ.val ((Q:ZMod p)*ξ)-1‖ ≤ 8*Q/(m₀:ℝ) := by
  obtain ⟨d,hd,hball⟩ := mem_biUnion.mp hξ
  have hd' := mem_range.mp hd
  obtain ⟨l,hl⟩ := hQ (d+1) (by omega) (by omega)
  have hld : l ≤ Q := by rw [hl]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hball' := ball_variation χ (mem_filter.mp hball).2
  have hv := char_nat_variation χ (((d+1:ℕ):ZMod p)*ξ) l
  have he : (l:ZMod p)*(((d+1:ℕ):ZMod p)*ξ) = (Q:ZMod p)*ξ := by
    rw [hl,Nat.cast_mul]; ring
  rw [he] at hv
  have hfloor := Nat.div_mul_le_self p (2*m₀)
  have hf : ((p/(2*m₀):ℕ):ℝ)*(2*(m₀:ℝ)) ≤ (p:ℝ) := by exact_mod_cast hfloor
  have hp0 : 0<(p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hm0 : 0<(m₀:ℝ) := by exact_mod_cast hm
  calc
    _ ≤ (l:ℝ)*(((p/(2*m₀):ℕ):ℝ)*‖χ.val 1-1‖) :=
      hv.trans (mul_le_mul_of_nonneg_left hball' (Nat.cast_nonneg _))
    _ ≤ (Q:ℝ)*(((p/(2*m₀):ℕ):ℝ)*(16/(p:ℝ))) := by gcongr
    _ ≤ (Q:ℝ)*(8/(m₀:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg Q)
      apply (le_div_iff₀ hm0).mpr
      field_simp
      nlinarith only [hf]
    _ = _ := by ring

end Erdos142Fourier
