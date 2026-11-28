import DensityFree
import RothConsequence
import ExtremalSpectrum

namespace Erdos142Ambient
open Finset Erdos142Window Real

theorem geometry_facts {N D : ℕ} (hD : 2≤D) (hbase : 10^13*loss D≤N) :
    0<loss D ∧ 0<N ∧ 1<N/(10^9*loss D) := by
  have hL : 0<loss D := Nat.mul_pos (stride_pos D) (pow_pos (by omega : 0<D) 9)
  refine ⟨hL,by omega,?_⟩
  change 2≤N/(10^9*loss D)
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  omega

theorem size_free_three_spectrum {S : Finset ℕ} {N D : ℕ}
    (hS : S⊆Icc 1 N) (hfree : ThreeAPFree (S:Set ℕ)) (hpos : S.Nonempty)
    (hD : 2≤D) (hbase : 10^13*loss D≤N) :
    ∀ p (hp : p.Prime), 2*N<p → p<4*N →
      witness S N D p hp (density S N) ((density S N)^2/(10^14*(loss D:ℝ))) := by
  rcases density_free_alternative S N D hS hD hbase with h|h
  · obtain ⟨hL,hn,_⟩ := geometry_facts hD hbase
    have hs := card_pos.mpr hpos
    have hα : 0<density S N := by unfold density; positivity
    rw [no_short_triples hfree,card_empty,Nat.cast_zero] at h
    exact False.elim ((show 0<(density S N)^3*N^2/(10^12*(loss D:ℝ)) by positivity).not_ge h)
  · exact h

theorem size_free_logarithmic {S : Finset ℕ} {N D : ℕ} (hS : S⊆Icc 1 N)
    (hfree : ThreeAPFree (S:Set ℕ)) (hpos : S.Nonempty)
    (hlog : 256≤log (N:ℝ)) (hD : 2≤D) (hcut : (D:ℝ)≤log (N:ℝ)/100) :
    ∀ p (hp : p.Prime), 2*N<p → p<4*N →
      witness S N D p hp (density S N) ((density S N)^2/(10^14*(loss D:ℝ))) := by
  obtain ⟨x,hx'⟩ := hpos
  have hn : 0<N := by have hh := mem_Icc.mp (hS hx'); omega
  have hn' : (0:ℝ)<N := by exact_mod_cast hn
  have h := logarithmic_budget hlog hcut
  have hx := exp_le_exp.mpr (show log (N:ℝ)/2≤log (N:ℝ) by linarith)
  rw [exp_log hn'] at hx
  apply size_free_three_spectrum hS hfree ⟨x,hx'⟩ hD
  have he : 10^13*(loss D:ℝ)≤N := by linarith only [h,hx,Nat.cast_nonneg (α:=ℝ) (loss D)]
  exact_mod_cast he

/-- A second minor-arc amplitude for every nonempty four-free set,
independent of the density or extremality of the set. -/
theorem four_free_noise_floor {S : Finset ℕ} {N D : ℕ} (hS : S⊆Icc 1 N)
    (h4 : FourFree S) (hpos : S.Nonempty) (hD : 2≤D) (hbase : 10^13*loss D≤N) :
    ∀ p (hp : p.Prime), 2*N<p → p<4*N →
      witness S N D p hp (density S N) (√(S.card:ℝ)/(40*(p:ℝ))) := by
  intro p hp hNp hpN
  by_contra hw
  obtain ⟨_,_,hm⟩ := geometry_facts hD hbase
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have hs : 0≤√(S.card:ℝ)/(40*(p:ℝ)) := by positivity
  have henergy : (p:ℝ)^2*(√(S.card:ℝ)/(40*(p:ℝ)))^2≤S.card/1000 := by
    rw [div_pow,sq_sqrt (by positivity),← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith only [mul_nonneg (sq_nonneg (p:ℝ)) (Nat.cast_nonneg (α:=ℝ) S.card)]
  have h := rich_if_no_witness hS hD hp hNp hpN hbase hs henergy hw 1 hm
  rw [mul_one] at h
  have hc := three_mul_starts_le h4 (stride_pos D)
  have hh : 3*((starts S (stride D)).card:ℝ) ≤ S.card := by exact_mod_cast hc
  have hcard : 0<(S.card:ℝ) := by exact_mod_cast card_pos.mpr hpos
  linarith

end Erdos142Ambient
