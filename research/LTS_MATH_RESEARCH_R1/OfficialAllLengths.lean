import LongSpectrum
import OfficialRoth

namespace Erdos142Ambient
open Finset Erdos142Window Erdos142Fourier

/-- Spectral tail obstruction for the exact progression-free predicate used
in the Erdős problem. K counts the gaps of a progression of length K+1. -/
theorem official_spectral_tail {S : Finset ℕ} {N p K : ℕ} (hp : p.Prime) [NeZero p]
    (hS : S⊆Icc 1 N) (hK : 0<K)
    (hfree : (S : Set ℕ).IsAPOfLengthFree ((K+1 : ℕ) : ℕ∞))
    (hNp : 2*N<p) (F : Finset (ZMod p)) (hsize : 100*K*(64*K)^F.card≤N) :
    (S.card:ℝ)/(16*K*p) ≤ ∑ j, ‖high F (balancedCoeff (standardCharacter p)
      (liftSet p S) (interval p N) (density S N)) j‖^2 := by
  apply beyond_any_length hp hS _ hK hNp F hsize
  intro x d hd hall
  exact (official_free_iff _ (K+1) (by omega)).mp hfree x d hd fun i hi => hall i (by omega)

end Erdos142Ambient
