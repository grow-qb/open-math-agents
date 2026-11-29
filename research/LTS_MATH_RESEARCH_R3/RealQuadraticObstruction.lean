import RealMassTransfer
import DigitGraph

namespace LTS142.RealPhases
open Finset Erdos142Fourier LTS142.Quadratic LTS142.DigitBox

theorem real_primes_obstruction {p K : ℕ} [NeZero p] [Fact p.Prime] (hk : 0<K)
    (large : 128*K^6≤p) : ∃ (g : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (H : Finset (ZMod p)),
    (∀ x, |g x|≤1) ∧
    (p:ℝ)^3≤549755813888*∑ h∈H, ‖derivative (standardCharacter p) (fun x => (g x:ℂ)) h (ξ h)‖^2 ∧
    (∀ a b, (K:ℝ)*‖chirp (standardCharacter p) (fun x => (g x:ℂ)) a b‖≤2) := by
  obtain ⟨f,ξ,H,hf,hm,hw⟩ := primes_obstruction (p:=p) hk large
  have hp : 2<p := by have z:=pow_pos hk 6; omega
  obtain ⟨k,t,save⟩ := choose_real (standardCharacter p) hp f H ξ
  refine ⟨rotated (standardCharacter p) t k f,ξ,H,rotated_bound _ hf t k,?_,
    rotated_weak _ (Nat.cast_nonneg K) hw t k⟩
  dsimp only [rd] at save
  linarith only [hm,save]

end LTS142.RealPhases
