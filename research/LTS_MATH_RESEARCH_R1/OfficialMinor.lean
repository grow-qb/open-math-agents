import DissociatedMinor
import OfficialAllLengths
import ExtremalSpectrum

namespace Erdos142Ambient
open Finset Real Erdos142Window

/-- Every positive interval has a nonempty maximizer of the pinned extremal
function, at every progression length at least two. -/
theorem official_extremizer {N K : ℕ} (hN : 0<N) (hK : 0<K) :
    ∃ S⊆Icc 1 N, (S:Set ℕ).IsAPOfLengthFree ((K+1:ℕ):ℕ∞) ∧
      S.card=Set.IsAPOfLengthFree.maxCard (K+1) N ∧ S.Nonempty := by
  let C := {Finset.card S | (S : Finset ℕ) (_ : S⊆Icc 1 N)
    (_ : (S:Set ℕ).IsAPOfLengthFree ((K+1:ℕ):ℕ∞))}
  have hsingleton : (({1}:Finset ℕ):Set ℕ).IsAPOfLengthFree ((K+1:ℕ):ℕ∞) := by
    apply (official_free_iff _ _ (by omega)).mpr
    intro x d hd hall
    have h₀ := hall 0 (by omega)
    have h₁ := hall 1 (by omega)
    simp at h₀ h₁
    omega
  have hmem : 1∈C := ⟨{1},by simpa using (show 1≤N by omega),hsingleton,by simp⟩
  have hb : BddAbove C := by
    refine ⟨(Icc 1 N).card,?_⟩
    rintro n ⟨S,hS,_,rfl⟩
    exact card_le_card hS
  obtain ⟨S,hS,hfree,hc⟩ := Nat.sSup_mem ⟨1,hmem⟩ hb
  have hpos := le_csSup hb hmem
  exact ⟨S,hS,hfree,hc,card_pos.mp (by omega)⟩

/-- The divisor cutoff may grow with N while leaving a logarithmic budget
for the rank and radius of the excluded spectrum. -/
theorem minor_log_budget {N D K r : ℕ} (hN : 0<N) (hK : 0<K) (hr : 0<r) (hD : 2≤D)
    (hlog : 256≤log (N:ℝ)) (hcut : (D:ℝ)≤log (N:ℝ)/100)
    (hs : log (100*(K:ℝ))+(r:ℝ)*log (64*((K:ℝ)*r))≤log (N:ℝ)/2) :
    100*K*(stride D*(64*(K*r))^r)*D^4≤N := by
  have hgeo := logarithmic_budget hlog hcut
  have hp : D^4≤D^9 := Nat.pow_le_pow_right (by omega) (by decide)
  have hq : stride D*D^4≤loss D := Nat.mul_le_mul_left _ hp
  have hq' : (stride D:ℝ)*(D:ℝ)^4≤(loss D:ℝ) := by exact_mod_cast hq
  have hgeo' : (stride D:ℝ)*(D:ℝ)^4≤exp (log (N:ℝ)/2) := by
    linarith only [hgeo,hq',Nat.cast_nonneg (α:=ℝ) (loss D)]
  have hsmall := exp_le_exp.mpr hs
  rw [exp_add,exp_log (by positivity),exp_nat_mul,exp_log (by positivity)] at hsmall
  have hmul := mul_le_mul hsmall hgeo' (by positivity) (exp_pos _).le
  rw [← exp_add,show log (N:ℝ)/2+log (N:ℝ)/2=log (N:ℝ) by ring,exp_log (by positivity)] at hmul
  exact_mod_cast (by nlinarith only [hmul] : 100*(K:ℝ)*(stride D*(64*(K*(r:ℝ)))^r)*D^4≤N)

/-- An extremizer for every fixed progression length carries a dissociated
family of large minor frequencies at every prime p>2N. -/
theorem official_extremal_minor {N D K r : ℕ} (hN : 0<N) (hK : 0<K) (hr : 0<r) (hD : 2≤D)
    (hsize : 100*K*(stride D*(64*(K*r))^r)*D^4≤N) :
    ∃ S⊆Icc 1 N, (S:Set ℕ).IsAPOfLengthFree ((K+1:ℕ):ℕ∞) ∧
      S.card=Set.IsAPOfLengthFree.maxCard (K+1) N ∧
      ∀ p (_hp : p.Prime) [NeZero p], 2*N<p →
        ∃ H⊆largeMinor S N D K p, AddDissociated (H:Set (ZMod p)) ∧ r<H.card := by
  obtain ⟨S,hS,hf,hmax,hn⟩ := official_extremizer hN hK
  refine ⟨S,hS,hf,hmax,?_⟩
  intro p hp inst hNp
  apply dissociated_large_minor hp hS _ hn hK hr hD hNp hsize
  intro x d hd hall
  exact (official_free_iff _ (K+1) (by omega)).mp hf x d hd fun i hi => hall i (by omega)

end Erdos142Ambient
