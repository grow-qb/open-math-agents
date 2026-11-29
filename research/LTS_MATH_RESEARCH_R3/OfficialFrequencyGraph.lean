import GraphFourthAverage
import SelectedGraphSpectrum
namespace LTS142.FrequencyGraph
open Finset Erdos142Fourier
variable {p : ℕ} [NeZero p]

theorem derivative_graph_energy (χ : Character p) (f : ZMod p → ℝ) (η : ℝ) (ξ : ZMod p → ZMod p)
    (bounded : ∀ x, |f x|≤1) (nonnegative : 0≤η) (mass : (p:ℝ)^3*η≤∑ h, ‖raw χ f h (ξ h)‖^2) :
    (p:ℝ)^3*η^4≤graphCount ξ := by
  obtain ⟨sel,selected⟩ := selected_mass χ f bounded ξ
  apply conclude_energy χ ξ sel nonnegative
  have pp : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  apply le_of_mul_le_mul_left (a:=(p:ℝ)) _ pp
  nlinarith only [mass,selected]

def sourceCount (ξ : ZMod p → ZMod p) :=
  ((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
    (fun q => q.1+q.2.1=q.2.2.1+q.2.2.2 ∧ ξ q.1+ξ q.2.1=ξ q.2.2.1+ξ q.2.2.2)).card

theorem same_ordered_count (ξ : ZMod p → ZMod p) : graphCount ξ=sourceCount ξ := by
  classical
  let A := univ.filter (fun q : P p × P p => dom q.1=dom q.2 ∧ cod ξ q.1=cod ξ q.2)
  let e := Equiv.prodAssoc (ZMod p) (ZMod p) (P p)
  change A.card=_
  rw [←card_image_of_injective A e.injective]; unfold sourceCount; congr 1; ext q
  constructor
  · intro h; obtain ⟨v,hv,rfl⟩:=mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
  intro h; refine mem_image.mpr ⟨e.symm q,mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply _⟩
  exact (mem_filter.mp h).2

end LTS142.FrequencyGraph
