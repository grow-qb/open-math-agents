import SignUnion
namespace LTS142.Rounding
open Finset Erdos142Fourier LTS142.RealPhases
variable {p : ℕ} [NeZero p] (χ : Character p)
abbrev Test (p : ℕ) := (ZMod p × ZMod p) × Bool × Bool
noncomputable def phase (a b x : ZMod p) := χ.val (-a*x^2-b*x)
noncomputable def test (j : Test p) (x : ZMod p) := sign j.2.2*component j.2.1 (phase χ j.1.1 j.1.2 x)

theorem test_bound (j : Test p) (x : ZMod p) : |test χ j x|≤1 := by
  rw [test,abs_mul,sign_abs,one_mul]; exact (component_bound _ _).trans_eq (χ.norm_one _)

noncomputable def raw (f : ZMod p → ℝ) (a b : ZMod p) := ∑ x, (f x:ℂ)*phase χ a b x

theorem raw_chirp (f : ZMod p → ℝ) (a b : ZMod p) : raw χ f a b=(p:ℂ)*chirp χ (fun x => (f x:ℂ)) a b := by
  rw [chirp_sum,←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast NeZero.ne p),one_mul]; rfl

theorem raw_noise (g : ZMod p → ℝ) (ω : ZMod p → Bool) (a b : ZMod p) (t u : Bool) :
    noise g (test χ ((a,b),t,u)) ω=sign u*component t
      (raw χ (fun x => sign (ω x)) a b-raw χ g a b) := by
  unfold noise test raw
  cases t <;> simp [component,Complex.mul_re,Complex.mul_im,mul_sum,←sum_sub_distrib] <;>
    apply sum_congr rfl <;> intro x _ <;> ring

theorem chirp_event {g : ZMod p → ℝ} {ω : ZMod p → Bool} {e : ℝ}
    (good : ¬∃ j : Test p, e*p≤noise g (test χ j) ω) (a b : ZMod p) :
    ‖chirp χ (fun x => (sign (ω x):ℂ)) a b-chirp χ (fun x => (g x:ℂ)) a b‖≤2*e := by
  let z := raw χ (fun x => sign (ω x)) a b - raw χ g a b
  have part (t : Bool) : |component t z|≤e*p := by
    have h₁ := lt_of_not_ge (fun h => good ⟨((a,b),t,true),h⟩)
    have h₂ := lt_of_not_ge (fun h => good ⟨((a,b),t,false),h⟩)
    rw [raw_noise] at h₁ h₂
    change sign true*component t z<_ at h₁; change sign false*component t z<_ at h₂
    simp [sign] at h₁ h₂
    rw [abs_le]; constructor <;> linarith only [h₁,h₂]
  have re : |z.re|≤e*p := part false
  have im : |z.im|≤e*p := part true
  have h := (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add re im)
  dsimp only [z] at h
  rw [raw_chirp,raw_chirp,←mul_sub,norm_mul,Complex.norm_natCast] at h
  apply le_of_mul_le_mul_left (a:=(p:ℝ)) _ (by exact_mod_cast NeZero.pos p)
  linarith only [h]

theorem chirp_probability {g : ZMod p → ℝ} (hg : ∀ x, |g x|≤1) {e : ℝ} (he : 0<e) (he' : e≤1) :
    prob g (fun ω => ∃ j : Test p, e*p≤noise g (test χ j) ω)≤4*(p:ℝ)^2*Real.exp (-(p:ℝ)*e^2/16) := by
  have h := family_tail hg (test χ) (test_bound χ) he he'
  simpa [Test,Fintype.card_prod,pow_two,mul_assoc,mul_left_comm,mul_comm] using h
end LTS142.Rounding
