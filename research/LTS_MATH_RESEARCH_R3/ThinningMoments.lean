import ThinningSpectrum

namespace LTS142.Thinning
open Finset Erdos142Fourier
variable {p : ℕ} [NeZero p] (χ : Character p)

theorem sum_first (hp : 6<p) : 2*(∑ x, profile χ x)=(p:ℝ) := by
  have mode (i : Fin 5) : (∑ x, term χ i x)=
      if key i=0 then (amp i:ℂ)*p else 0 := by
    simp only [term,←mul_sum,χ.orth,small_mod (show |key i|<(p:ℤ) by
      have := key_bounds i; rw [abs_lt]; constructor <;> omega)]
    split_ifs <;> simp
  have h : 8*(∑ x, (profile χ x:ℂ))=(4:ℂ)*p := by
    rw [mul_sum]; simp_rw [expansion]; rw [sum_comm]; simp_rw [mode]
    simp [Fin.sum_univ_succ,key,amp]
  have hh := congrArg Complex.re h
  simp [Complex.mul_re] at hh
  linarith

theorem sum_third (hp : 6<p) :
    256*(∑ x : ZMod p, ∑ h : ZMod p, profile χ x*profile χ (x+h)*profile χ (x+2*h))=31*(p:ℝ)^2 := by
  let F (x h : ZMod p) (i j k : Fin 5) :=
    term χ i x * term χ j (x+h) * term χ k (x+2*h)
  have row (x h : ZMod p) :
      512*((profile χ x:ℂ)*profile χ (x+h)*profile χ (x+2*h))=∑ i, ∑ j, ∑ k, F x h i j k := by
    calc _ = (8*(profile χ x:ℂ))*(8*(profile χ (x+h):ℂ))*(8*(profile χ (x+2*h):ℂ)) := by ring
         _ = _ := by simp only [expansion,F,mul_sum,sum_mul]
                     conv_lhs => rw [sum_comm]; enter [2,j]; rw [sum_comm]
                     rw [sum_comm]
  let G (i j k : Fin 5) : ℤ := if key i+key j+key k=0 ∧ key j+2*key k=0 then amp i*amp j*amp k else 0
  have mode (i j k : Fin 5) : (∑ x, ∑ h, F x h i j k)=(G i j k:ℂ)*(p:ℂ)^2 := by
    dsimp [F,G]; rw [terms_twice]
    have a := key_bounds i; have b := key_bounds j; have c := key_bounds k
    simp only [small_mod (show |key i+key j+key k|<(p:ℤ) by rw [abs_lt]; constructor <;> omega),
        small_mod (show |key j+2*key k|<(p:ℤ) by rw [abs_lt]; constructor <;> omega)]
    split_ifs <;> push_cast <;> ring
  have sw {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
      (f : α → β → γ → δ → ε → ℂ) :
      (∑ x, ∑ h, ∑ i, ∑ j, ∑ k, f x h i j k) = ∑ i, ∑ j, ∑ k, ∑ x, ∑ h, f x h i j k := by
    conv_lhs =>
      enter [2,x]; rw [sum_comm]; enter [2,i]; rw [sum_comm]; enter [2,j]; rw [sum_comm]
    rw [sum_comm]; congr 1; ext i; rw [sum_comm]; congr 1; ext j; rw [sum_comm]
  have count : (∑ i, ∑ j, ∑ k, (G i j k:ℂ))=62 := by exact_mod_cast sum_modes_cube
  have h : 512*(∑ x : ZMod p, ∑ h : ZMod p, (profile χ x:ℂ)*profile χ (x+h)*profile χ (x+2*h))=
      62*(p:ℂ)^2 := by
    simp_rw [mul_sum,row]; rw [sw F]; simp_rw [mode,←sum_mul,count]
  have hh := congrArg Complex.re h
  simp [Complex.mul_re,pow_two] at hh
  rw [pow_two]; linarith
end LTS142.Thinning
