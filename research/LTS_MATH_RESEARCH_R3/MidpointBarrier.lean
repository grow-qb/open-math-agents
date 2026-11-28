import IntervalMidpointBasis
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace LTS142.Rulers
open Finset

/-- Bellman inequalities of the midpoint walk of archodev, note 220880.
The potential is read in expectation units, one unit for a legal move. -/
def admissible (S : Finset ℕ) (U : ℕ → ℝ) : Prop :=
  (∀ x∈S, 0≤U x) ∧ ∀ x∈S, ∀ d : ℕ, 0<d → d≤x → x-d∈S → x+d∈S →
    U (x-d)+U (x+d)+2≤2*U x

def quad (l r : ℕ) (x : ℕ) : ℝ := ((x:ℝ)-l)*((r:ℝ)-x)

theorem quad_midpoint {l r x d : ℕ} (hd : d≤x) :
    quad l r (x-d)+quad l r (x+d)=2*quad l r x-2*(d:ℝ)^2 := by
  simp only [quad,Nat.cast_sub hd,Nat.cast_add]
  ring

theorem quad_edge {l r x B : ℕ} (hx : x∈Icc l r) (he : x≤l+B ∨ r≤x+B) :
    quad l r x≤(B:ℝ)*((r:ℝ)-l) := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hx
  have hl' : (l:ℝ)≤x := by exact_mod_cast hl
  have hr' : (x:ℝ)≤r := by exact_mod_cast hr
  unfold quad
  rcases he with ha|ha
  · have hh : (x:ℝ)≤(l:ℝ)+B := by exact_mod_cast ha
    have h₁ := mul_le_mul_of_nonneg_right (show (x:ℝ)-l≤B by linarith) (sub_nonneg.mpr hr')
    have h₂ := mul_le_mul_of_nonneg_left (show (r:ℝ)-x≤r-l by linarith) (Nat.cast_nonneg (α:=ℝ) B)
    linarith only [h₁,h₂]
  · have hh : (r:ℝ)≤(x:ℝ)+B := by exact_mod_cast ha
    have h₁ := mul_le_mul_of_nonneg_left (show (r:ℝ)-x≤B by linarith) (sub_nonneg.mpr hl')
    have h₂ := mul_le_mul_of_nonneg_right (show (x:ℝ)-l≤r-l by linarith) (Nat.cast_nonneg (α:=ℝ) B)
    linarith only [h₁,h₂]

/-- A quadratic lower barrier for every admissible lifetime. It suffices
that each selected interior center has one legal short move. -/
theorem midpoint_barrier {l r B : ℕ} (S : Finset ℕ) (U : ℕ → ℝ)
    (hU : admissible S U)
    (hmove : ∀ x∈S, l+B<x → x+B<r → ∃ d : ℕ, 0<d ∧ d<B ∧ x-d∈S ∧ x+d∈S)
    {x : ℕ} (hx : x∈S) (hxl : x∈Icc l r) :
    quad l r x-(B:ℝ)*((r:ℝ)-l)≤(B:ℝ)^2*U x := by
  classical
  let E := S ∩ Icc l r
  let f (z : ℕ) := (B:ℝ)^2*U z-quad l r z
  have hEx : x∈E := mem_inter.mpr ⟨hx,hxl⟩
  obtain ⟨y,hy,hmin⟩ := E.exists_min_image f ⟨x,hEx⟩
  have hcmp := hmin x hEx
  obtain ⟨hyS,hyI⟩ := mem_inter.mp hy
  have hlr := mem_Icc.mp hyI
  by_cases hedge : y≤l+B ∨ r≤y+B
  · have he := quad_edge hyI hedge
    have hnon := mul_nonneg (sq_nonneg (B:ℝ)) (hU.1 _ hyS)
    dsimp only [f] at hcmp
    linarith only [he,hnon,hcmp]
  · obtain ⟨d,hd,hb,h₀,h₂⟩ := hmove y hyS (by omega) (by omega)
    have hd' : d≤y := by omega
    have hl := hmin (y-d) (mem_inter.mpr ⟨h₀,mem_Icc.mpr ⟨by omega,by omega⟩⟩)
    have hr := hmin (y+d) (mem_inter.mpr ⟨h₂,mem_Icc.mpr ⟨by omega,by omega⟩⟩)
    have hbell := mul_le_mul_of_nonneg_left (hU.2 _ hyS _ hd hd' h₀ h₂) (sq_nonneg (B:ℝ))
    have hq := quad_midpoint (l:=l) (r:=r) hd'
    have hsq : (d:ℝ)^2<(B:ℝ)^2 := by
      apply pow_lt_pow_left₀ (by exact_mod_cast hb) (by positivity) (by decide)
    dsimp only [f] at hl hr
    exfalso
    nlinarith only [hl,hr,hbell,hq,hsq]

end LTS142.Rulers
