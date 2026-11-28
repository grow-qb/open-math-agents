import AmbientAlternative

/-! One rational rotation recognizes exactly the finite set of positive
differences divisible by Q and at most N/B, including the endpoint. -/
namespace Erdos142Ambient

noncomputable def gridRotation (N Q : ℕ) : ℝ :=
  (1+1/(8*((N:ℝ)+1)))/Q

theorem near_grid_iff {d N Q B : ℕ} (hQ : 0<Q) (hB : 0<B) (hd : d≤N) :
    (∃ z : ℤ, |gridRotation N Q*(d:ℝ)-z| < 1/(8*((Q*B:ℕ):ℝ))) ↔
      Q∣d ∧ B*d≤N := by
  have hq : (0:ℝ)<Q := by exact_mod_cast hQ
  have hb : (0:ℝ)<B := by exact_mod_cast hB
  have hN : 0<(N:ℝ)+1 := by positivity
  have hc : 0<(8:ℝ)*((N:ℝ)+1) := by positivity
  have hd' : (d:ℝ)≤N := by exact_mod_cast hd
  have hc₁ : (1:ℝ)≤B := by exact_mod_cast hB
  have hscaled (z : ℤ) :
      |gridRotation N Q*(d:ℝ)-z| < 1/(8*((Q*B:ℕ):ℝ)) ↔
        |((d:ℝ)-(Q:ℝ)*z)+(d:ℝ)/(8*((N:ℝ)+1))| < 1/(8*(B:ℝ)) := by
    have he : ((d:ℝ)-(Q:ℝ)*z)+(d:ℝ)/(8*((N:ℝ)+1))=(Q:ℝ)*(gridRotation N Q*d-z) := by
      unfold gridRotation
      field_simp; ring
    rw [he,abs_mul,abs_of_pos hq,Nat.cast_mul,lt_div_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith only [h]
  have hquarter : (d:ℝ)/(8*((N:ℝ)+1)) < 1/4 := by
    apply (div_lt_iff₀ hc).mpr; linarith
  have hsmall : 1/(8*(B:ℝ))≤1/8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨hl,hu⟩ := abs_lt.mp ((hscaled z).mp h)
    have hnonneg : 0≤(d:ℝ)/(8*((N:ℝ)+1)) := by positivity
    have hl' : (-1:ℝ)<(d:ℝ)-Q*z := by linarith
    have hu' : (d:ℝ)-Q*z<1 := by linarith
    have hlz : (-1:ℤ)<(d:ℤ)-Q*z := by exact_mod_cast hl'
    have huz : (d:ℤ)-Q*z<1 := by exact_mod_cast hu'
    have he : (d:ℤ)=(Q:ℤ)*z := by omega
    have hreal : (d:ℝ)=(Q:ℝ)*z := by exact_mod_cast he
    have hr : (d:ℝ)/(8*((N:ℝ)+1))<1/(8*(B:ℝ)) := by linarith only [hu,hreal]
    have hmul := (div_lt_div_iff₀ hc (by positivity : (0:ℝ)<8*B)).mp hr
    have hbd : (B:ℝ)*d < (N:ℝ)+1 := by linarith
    have hn : B*d<N+1 := by exact_mod_cast hbd
    exact ⟨by exact_mod_cast (show (Q:ℤ)∣(d:ℤ) from ⟨z,he⟩),by omega⟩
  · rintro ⟨⟨u,hu⟩,hbd⟩
    refine ⟨(u:ℤ),(hscaled _).mpr ?_⟩
    have he : (d:ℝ)=(Q:ℝ)*u := by exact_mod_cast hu
    rw [Int.cast_natCast,show (d:ℝ)-Q*u=0 by linarith,zero_add,abs_of_nonneg (by positivity)]
    apply (div_lt_div_iff₀ hc (by positivity)).mpr
    have hr : (B:ℝ)*d≤N := by exact_mod_cast hbd
    linarith

end Erdos142Ambient
