import LongSpectrum

namespace Erdos142Ambient
open Finset Erdos142Window Erdos142Fourier Erdos142Arcs
variable {p : ℕ} [NeZero p]

/-- Signed words of length at most R in the specified generators. -/
def InSpan (G : Finset (ZMod p)) (R : ℕ) (j : ZMod p) : Prop :=
  ∃ w : List (ZMod p), w.sum=j ∧ w.length≤R ∧ ∀ a∈w, a∈G ∨ -a∈G

theorem word_variation (χ : Character p) (q : ZMod p) (w : List (ZMod p)) (ε : ℝ)
    (hw : ∀ a∈w, ‖χ.val (q*a)-1‖≤ε) :
    ‖χ.val (q*w.sum)-1‖≤w.length*ε := by
  induction w with
  | nil => simp [χ.zero]
  | cons a l ih =>
    have ha := hw a (by simp)
    have hl := ih (fun b hb => hw b (by simp [hb]))
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, χ.add]
    have he : χ.val (q*a)*χ.val (q*l.sum)-1 =
        χ.val (q*a)*(χ.val (q*l.sum)-1)+(χ.val (q*a)-1) := by ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [Complex.norm_mul,χ.norm_one,one_mul]
    nlinarith only [ha,hl]

theorem span_variation {G : Finset (ZMod p)} {R : ℕ} (χ : Character p) (q : ZMod p)
    {ε : ℝ} (he : 0≤ε) (hG : ∀ j∈G, ‖χ.val (q*j)-1‖≤ε)
    {j : ZMod p} (hj : InSpan G R j) : ‖χ.val (q*j)-1‖≤R*ε := by
  obtain ⟨w,rfl,hl,hw⟩ := hj
  apply (word_variation χ q w ε ?_).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) he)
  intro a ha
  rcases hw a ha with h|h
  · exact hG a h
  · simpa only [mul_neg,char_neg_distance] using hG (-a) h

theorem small_phase_of_ball {K : ℕ} (hK : 0<K) (hp : 8≤p) {a : ZMod p}
    (ha : a∈ball (p/(64*K))) : ‖(standardCharacter p).val a-1‖ ≤ 1/(4*(K:ℝ)) := by
  apply (ball_variation (standardCharacter p) ha).trans
  apply (mul_le_mul_of_nonneg_left (generator_bound hp) (Nat.cast_nonneg (p/(64*K)))).trans
  have hdiv : ((p/(64*K):ℕ):ℝ)*(64*(K:ℝ))≤p := by exact_mod_cast Nat.div_mul_le_self p (64*K)
  have hp' : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  have hk' : (0:ℝ)<K := by exact_mod_cast hK
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hp' (by positivity)).mpr
  nlinarith only [hdiv]

/-- One positive step approximates the signed span and is divisible by an
arbitrarily prescribed stride. Its cost depends on rank and word radius. -/
theorem fit_stride_span (Q K R : ℕ) (hQ : 0<Q) (hK : 0<K) (hR : 0<R) (hp : 8≤p)
    (G : Finset (ZMod p)) :
    ∃ q : ℕ, 0<q ∧ Q∣q ∧ q≤Q*(64*(K*R))^G.card ∧
      ∀ j, InSpan G R j → ‖(standardCharacter p).val ((q:ZMod p)*j)-1‖≤1/(4*(K:ℝ)) := by
  let H := G.image (fun j => (Q:ZMod p)*j)
  obtain ⟨e,he,hel,hfit⟩ := fit_box (64*(K*R)) (by positivity) H
  refine ⟨Q*e,Nat.mul_pos hQ he,dvd_mul_right _ _,?_,?_⟩
  · apply Nat.mul_le_mul_left Q
    exact hel.trans (Nat.pow_le_pow_right (by positivity) card_image_le)
  · intro j hj
    have hg (a) (ha : a∈G) :
        ‖(standardCharacter p).val (((Q*e:ℕ):ZMod p)*a)-1‖≤1/(4*((K*R:ℕ):ℝ)) := by
      have hh := small_phase_of_ball (Nat.mul_pos hK hR) hp (hfit ((Q:ZMod p)*a) (mem_image_of_mem _ ha))
      simpa only [Nat.cast_mul,mul_left_comm,mul_assoc,mul_comm] using hh
    have hh := span_variation (standardCharacter p) ((Q*e:ℕ):ZMod p)
      (ε:=1/(4*((K*R:ℕ):ℝ))) (by positivity) hg hj
    apply hh.trans_eq
    push_cast
    field_simp

end Erdos142Ambient
