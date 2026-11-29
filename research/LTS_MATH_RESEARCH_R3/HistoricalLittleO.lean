import RationalArcCriterion
import Mathlib.Analysis.Asymptotics.Defs
namespace LTS142.Charts
open Filter Asymptotics LTS142.Gap

theorem ratio_iff_littleO : ratioDiverges (fun _ => True) ↔
    (fun N : ℕ => (extrem 3 N:ℝ)) =o[atTop] (fun N : ℕ => (extrem 4 N:ℝ)) := by
  rw [isLittleO_iff_nat_mul_le]
  constructor
  · intro h T; obtain ⟨L,all⟩:=h T
    apply eventually_atTop.mpr; refine ⟨max L 1,?_⟩
    intro N ge; simp only [Real.norm_natCast]
    exact_mod_cast all N ((le_max_left _ _).trans ge) ((le_max_right _ _).trans ge) trivial
  intro h T; obtain ⟨L,all⟩:=eventually_atTop.mp (h T)
  refine ⟨L,?_⟩; intro N ge _ _
  have atN:=all N ge; simp only [Real.norm_natCast] at atN
  exact_mod_cast atN

theorem littleO_on_uniform {H W P : ℕ} (hp : 0<P) (hw : 0<W) :
    ((fun N : ℕ => (extrem 3 N:ℝ)) =o[atTop] (fun N : ℕ => (extrem 4 N:ℝ))) ↔
      ratioDiverges (uniformLength H W P) := ratio_iff_littleO.symm.trans (historical_uniform_iff hp hw)
end LTS142.Charts
