import AmbientAlternative

/-! For the full interval the balanced transform vanishes identically.
Consequently the prescribed step cutoff imposes a necessary scale on any
all-set alternative with two strictly positive conclusions. -/

namespace Erdos142Ambient
open Finset Erdos142Window Erdos142Direct Erdos142Fourier

theorem full_density {N : ℕ} (h : 0<N) : density (Icc 1 N) N=1 := by
  simp [density,Nat.ne_of_gt h]

theorem full_no_witness {N D p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 0<s) :
    ¬ witness (Icc 1 N) N D p hp 1 s := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rintro ⟨j,_,hj⟩
  have hz : balancedCoeff (standardCharacter p) (liftSet p (Icc 1 N)) (interval p N) 1 j=0 := by
    simp [balancedCoeff,interval,hat]
  rw [hz,norm_zero] at hj
  exact hs.not_ge hj

theorem step_cost {S : Finset ℕ} {Q B N : ℕ} (z : ℕ×ℕ)
    (hz : z∈shortPairs S Q B N) : B*Q≤N := by
  obtain ⟨_,hne,hdvd,hsize,_⟩ := mem_filter.mp hz
  have hd₀ : (z.2:ℤ)-z.1 ≠ 0 := by omega
  have ha := Int.natAbs_dvd_natAbs.mpr hdvd
  rw [Int.natAbs_natCast] at ha
  exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Int.natAbs_pos.mpr hd₀) ha)).trans hsize

theorem no_frames_below_step (S : Finset ℕ) {Q B N : ℕ} (h : N<B*Q) :
    shortPairs S Q B N=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  exact fun z hz => h.not_ge (step_cost z hz)

/-- Both branches fail below the first allowed step on a full interval,
for any fixed ambient prime and any positive spectral threshold. -/
theorem full_interval_obstruction {D N p : ℕ} (hN : 0<N) (hp : p.Prime)
    (h : N < 10^9*loss D) {s : ℝ} (hs : 0<s) :
    (shortPairs (Icc 1 N) (stride D) (10^9*D^9) N).card=0 ∧
    ¬ witness (Icc 1 N) N D p hp (density (Icc 1 N) N) s := by
  have hh : N < (10^9*D^9)*stride D := by
    convert h using 1; unfold loss; ring
  rw [no_frames_below_step _ hh,card_empty,full_density hN]
  exact ⟨rfl,full_no_witness hp hs⟩

end Erdos142Ambient
