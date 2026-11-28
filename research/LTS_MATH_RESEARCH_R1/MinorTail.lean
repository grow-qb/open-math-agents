import FrequencySpan

namespace Erdos142Ambient
open Finset Erdos142Window Erdos142Fourier Erdos142Arcs
variable {p : ℕ} [NeZero p]

/-- An interval-scale major-arc union together with any bounded signed
span still misses a proportion of the energy of a progression-free set. -/
theorem minor_tail_span {S : Finset ℕ} {N D K R : ℕ} (hp : p.Prime)
    (hS : S⊆Icc 1 N) (hfree : NoProgression S K) (hK : 0<K) (hR : 0<R) (hD : 2≤D)
    (hNp : 2*N<p) (G U : Finset (ZMod p))
    (hc : ∀ j∈U, j∈modes D (N/D^4) ∨ InSpan G R j)
    (hsize : 100*K*(stride D*(64*(K*R))^G.card)*D^4≤N) :
    (S.card:ℝ)/(16*K*p) ≤ ∑ j, ‖high U (balancedCoeff (standardCharacter p)
      (liftSet p S) (interval p N) (density S N)) j‖^2 := by
  let M := stride D*(64*(K*R))^G.card
  let m := N/D^4
  have hQ := stride_pos D
  have hM : 0<M := by dsimp [M]; positivity
  have hd : 0<D^4 := by positivity
  have hm : 100*K*M≤m := (Nat.le_div_iff_mul_le hd).mpr hsize
  have hb₀ : 100≤100*K*M := (Nat.le_mul_of_pos_right _ hK).trans (Nat.le_mul_of_pos_right _ hM)
  have hb : 8≤p := by have := Nat.div_le_self N (D^4); dsimp [m] at hm; omega
  obtain ⟨q,hq,hQq,hql,hspan⟩ := fit_stride_span (stride D) K R hQ hK hR hb G
  have hqm : 100*K*q≤m := (Nat.mul_le_mul_left (100*K) hql).trans hm
  apply run_band hp hS hfree hK hq (hqm.trans (Nat.div_le_self ..)) hNp U
  intro j hj
  rcases hc j hj with harc|hs
  · have hmpos : 0<m := by omega
    have ht := major_generator (standardCharacter p) (Q:=q) hmpos
      (fun _ h₁ h₂ => (dvd_stride h₁ h₂).trans hQq) (generator_bound hb) harc
    apply ht.trans
    have hm' : 100*(K:ℝ)*q≤m := by exact_mod_cast hqm
    have hk' : (0:ℝ)<K := by exact_mod_cast hK
    apply (div_le_div_iff₀ (by exact_mod_cast hmpos) (by positivity)).mpr
    nlinarith only [hm',Nat.cast_nonneg (α:=ℝ) q,mul_nonneg hk'.le (Nat.cast_nonneg (α:=ℝ) q)]
  · exact hspan j hs

omit [NeZero p] in
theorem generator_in_span {G : Finset (ZMod p)} {j : ZMod p} (hj : j∈G) : InSpan G 1 j := by
  exact ⟨[j],by simp,by simp,by simpa using Or.inl (b:=-j∈G) hj⟩

/-- The large minor frequencies have unbounded cardinality for each fixed
D and progression length as the interval grows. All quantities are finite. -/
noncomputable def largeMinor (S : Finset ℕ) (N D K p : ℕ) [NeZero p] : Finset (ZMod p) :=
  univ.filter fun j => j∉modes D (N/D^4) ∧ (S.card:ℝ)/(32*K*p^2) ≤
    ‖balancedCoeff (standardCharacter p) (liftSet p S) (interval p N) (density S N) j‖^2

theorem escape_large_minor {S : Finset ℕ} {N D K R : ℕ} (hp : p.Prime)
    (hS : S⊆Icc 1 N) (hfree : NoProgression S K) (hn : S.Nonempty) (hK : 0<K)
    (hR : 0<R) (hD : 2≤D) (hNp : 2*N<p) (G : Finset (ZMod p))
    (hsize : 100*K*(stride D*(64*(K*R))^G.card)*D^4≤N) :
    ∃ j∈largeMinor S N D K p, ¬InSpan G R j := by
  classical
  by_contra! hcover
  let T := largeMinor S N D K p
  let C := modes (p:=p) D (N/D^4)
  let U := C∪T
  let c := balancedCoeff (standardCharacter p) (liftSet p S) (interval p N) (density S N)
  let s := (S.card:ℝ)/(32*K*p^2)
  have hs : 0≤s := by dsimp [s]; positivity
  have hlow := minor_tail_span hp hS hfree hK hR hD hNp G U
    (fun j hj => (mem_union.mp hj).imp_right (hcover j)) hsize
  have hpt (j : ZMod p) : ‖high U c j‖^2≤s := by
    by_cases hj : j∈U
    · simpa [high,hj] using hs
    · have hC : j∉C := fun h => hj (mem_union_left T h)
      have hG : j∉T := fun h => hj (mem_union_right C h)
      have hlt : ¬ s≤‖c j‖^2 := fun h => hG (mem_filter.mpr ⟨mem_univ _,hC,h⟩)
      simpa [high,hj] using (le_of_lt (lt_of_not_ge hlt))
  have hub := sum_le_sum (s:=univ) (fun j _ => hpt j)
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hub
  change (S.card:ℝ)/(16*K*p)≤∑ j, ‖high U c j‖^2 at hlow
  have h := hlow.trans hub
  have hp' : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hk' : (0:ℝ)<K := by exact_mod_cast hK
  have ha : (0:ℝ)<S.card := by exact_mod_cast card_pos.mpr hn
  dsimp [s] at h
  field_simp at h
  nlinarith only [h,ha]

theorem many_minor_frequencies {S : Finset ℕ} {N D K r : ℕ} (hp : p.Prime)
    (hS : S⊆Icc 1 N) (hfree : NoProgression S K) (hn : S.Nonempty) (hK : 0<K) (hD : 2≤D)
    (hNp : 2*N<p) (hsize : 100*K*(stride D*(64*K)^r)*D^4≤N) :
    r<(largeMinor S N D K p).card := by
  classical
  by_contra! hcard
  let G := largeMinor S N D K p
  have hpow := Nat.pow_le_pow_right (n:=64*K) (by positivity) hcard
  have hbound : 100*K*(stride D*(64*(K*1))^G.card)*D^4≤N := by
    simp only [mul_one]
    exact (Nat.mul_le_mul_right (D^4) (Nat.mul_le_mul_left (100*K) (Nat.mul_le_mul_left (stride D) hpow))).trans hsize
  obtain ⟨j,hj,hout⟩ := escape_large_minor hp hS hfree hn hK (by decide : 0<1) hD hNp G hbound
  exact hout (generator_in_span hj)

end Erdos142Ambient
