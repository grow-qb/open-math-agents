import DigitBessel
import DigitMass
import Mathlib.Data.Nat.Sqrt

namespace LTS142.DigitBox
open Finset Filter Erdos142Fourier LTS142.Quadratic

theorem parameter_range {p K : ℕ} (hK : 0<K) (large : 128*K^6≤p) :
    ∃ m : ℕ, K^3≤m ∧ 128*m^2≤p ∧ p≤512*m^2 := by
  let m := (p/128).sqrt
  have sq : m^2≤p/128 := Nat.sqrt_le' _
  have hi := Nat.lt_succ_sqrt' (p/128)
  change p/128<(m+1)^2 at hi
  have base : (K^3)^2≤p/128 := (Nat.le_div_iff_mul_le (by decide : 0<128)).mpr (by
    rw [←pow_mul]; simpa [Nat.mul_comm] using large)
  have floor : K^3≤m := by
    by_contra! h; have z := Nat.pow_le_pow_left (show m+1≤K^3 by omega) 2; omega
  have mp : 0<m := (pow_pos hK _).trans_le floor
  refine ⟨m,floor,by omega,?_⟩
  have zz := Nat.pow_le_pow_left (show m+1≤2*m by omega) 2
  nlinarith only [show p<128*((m+1)^2) by omega,zz]

theorem weak_global {p : ℕ} [NeZero p] [Fact p.Prime] {m K : ℕ} (hK : 0<K)
    (budget : K^3≤m) (room : 128*m^2≤p) (a b : ZMod p) :
    (K:ℝ)*‖hat (standardCharacter p) (twist (standardCharacter p) a (signal (standardCharacter p) m)) b‖≤2 := by
  let χ := standardCharacter p
  have hp : 0<(p:ℝ) := by exact_mod_cast NeZero.pos p
  have k2 : K^2≤K^3 := Nat.pow_le_pow_right hK (by decide)
  have m2 : m≤m^2 := by simpa [pow_two] using Nat.le_mul_self m
  have mp : 0<m := (pow_pos hK 3).trans_le budget
  have hsq : 0<m^2 := by positivity
  obtain ⟨y,hy,ys,est⟩ := uniform_chirp χ (t:=K^2) (by positivity) (by omega) (by omega)
    (by omega : 16*m^2≤p) a b
  push_cast at ys est
  have yp : (K:ℝ)*y≤p := (sq_le_sq₀ (by positivity) hp.le).mp (by nlinarith only [ys])
  have room' : 128*(m:ℝ)^2≤p := by exact_mod_cast room
  have gain := generator_bound (p:=p) (by omega)
  have tiny : (m:ℝ)^2*‖χ.val 1-1‖≤1 := by
    have h := mul_le_mul_of_nonneg_left gain (by positivity : 0≤(m:ℝ)^2)
    apply h.trans; rw [←mul_div_assoc,div_le_iff₀ hp]; linarith only [room',sq_nonneg (m:ℝ)]
  have bound := mul_le_mul_of_nonneg_right tiny (show 0≤2*(K:ℝ)^2*m by positivity)
  have E : ‖coefficient χ m a b‖≤y+4*(m:ℝ)*K^2 := by nlinarith only [est,bound]
  have EN := mul_le_mul_of_nonneg_left E (Nat.cast_nonneg (α:=ℝ) K)
  rw [←coeff_is_hat,norm_mul,Complex.norm_natCast] at EN
  have bm : (K:ℝ)^3≤m := by exact_mod_cast budget
  change (K:ℝ)*‖hat χ (twist χ a (signal χ m)) b‖≤2
  apply le_of_mul_le_mul_left (a:=(p:ℝ)) _ hp
  nlinarith only [EN,yp,room',mul_le_mul_of_nonneg_right bm (Nat.cast_nonneg (α:=ℝ) m),sq_nonneg (m:ℝ)]

/-- Constant derivative mass on a thin frequency graph can coexist with
arbitrarily small correlation against every global quadratic phase, for
every prime above the indicated threshold. -/
theorem primes_obstruction {p K : ℕ} [NeZero p] [Fact p.Prime] (hK : 0<K) (large : 128*K^6≤p) :
    ∃ (f : ZMod p → ℂ) (ξ : ZMod p → ZMod p) (H : Finset (ZMod p)),
      (∀ x, ‖f x‖≤1) ∧
      (p:ℝ)^3≤34359738368*∑ h∈H, ‖derivative (standardCharacter p) f h (ξ h)‖^2 ∧
      ∀ a b, (K:ℝ)*‖hat (standardCharacter p) (twist (standardCharacter p) a f) b‖≤2 := by
  obtain ⟨m,budget,room,cap⟩ := parameter_range hK large
  have hm : 0<m := (pow_pos hK 3).trans_le budget
  refine ⟨signal (standardCharacter p) m,frequency m,strongShifts p m,signal_bounded _ (by omega),?_,
    weak_global hK budget room⟩
  have mass := mass_on_shifts (p:=p) hm room
  have prop : (p:ℝ)≤512*(m:ℝ)^2 := by exact_mod_cast cap
  have cube := pow_le_pow_left₀ (Nat.cast_nonneg p) prop 3
  nlinarith only [cube,mass]

end LTS142.DigitBox
