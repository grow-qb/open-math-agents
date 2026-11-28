import UniformGrid
import Mathlib.Analysis.Real.Sqrt

namespace Erdos142Ambient
open Finset Erdos142Window Real

theorem size_free_count {S : Finset ℕ} {N D : ℕ} (hS : S⊆Icc 1 N)
    (hD : 2≤D) (hbase : 10^13*loss D≤N)
    (hrich : ∀ e : ℕ, e<N/(10^9*loss D) →
      9*(S.card:ℝ)/10≤((starts S (stride D*e)).card:ℝ)) :
    density S N*N^2/(10^10*(loss D:ℝ)) ≤ ((shortPairs S (stride D) (10^9*D^9) N).card:ℝ) := by
  let L := loss D
  let Q := stride D
  let m := N/(10^9*L)
  have hL : 0<L := Nat.mul_pos (stride_pos D) (pow_pos (by omega : 0<D) 9)
  have hn : 0<N := by change 10^13*L≤N at hbase; omega
  have hm : 4≤m := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    exact (Nat.mul_le_mul_right L (by decide : 4*10^9≤10^13) |>.trans hbase) |> fun h => by
      simpa only [mul_assoc] using h
  have hwin : N≤2*10^9*L*m := by
    obtain ⟨_,h,_⟩ := Erdos142Arcs.floor_window (N:=N) (by positivity : 0<10^9*L)
      (by change 10^13*L≤N at hbase; omega)
    simpa only [mul_assoc] using h
  have hsum := sum_le_sum (s:=range (m-1)) fun e he =>
    hrich (e+1) (by change e+1<m; have := mem_range.mp he; omega)
  simp only [sum_const,card_range,nsmul_eq_mul] at hsum
  have hle : (∑ e ∈ range (m-1), ((starts S (Q*(e+1))).card:ℝ)) ≤
      ∑ e ∈ range m, ((starts S (Q*(e+1))).card:ℝ) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)
  have hf := shortPairs_card S (stride_pos D) (show 0<10^9*D^9 by positivity) N
  have he : (10^9*D^9)*stride D=10^9*L := by dsimp [L,loss]; ring
  rw [he] at hf
  have hr : ((shortPairs S Q (10^9*D^9) N).card:ℝ)=2*∑ e ∈ range m, ((starts S (Q*(e+1))).card:ℝ) := by exact_mod_cast hf
  have hd := (density_facts hS hn).2.2
  have hcomp : (m:ℝ) ≤ 2*((m-1:ℕ):ℝ) := by exact_mod_cast (show m≤2*(m-1) by omega)
  have hc := mul_le_mul_of_nonneg_right hcomp (Nat.cast_nonneg S.card : (0:ℝ)≤S.card)
  have hh : (m:ℝ)*(S.card:ℝ) ≤ 2*((shortPairs S Q (10^9*D^9) N).card:ℝ) := by
    nlinarith only [hsum,hle,hr,hc,mul_nonneg (Nat.cast_nonneg (m-1)) (Nat.cast_nonneg (α:=ℝ) S.card)]
  have hWr : (N:ℝ) ≤ 2*10^9*(L:ℝ)*m := by exact_mod_cast hwin
  have hz := mul_le_mul_of_nonneg_right hWr (Nat.cast_nonneg (α:=ℝ) S.card)
  have hz' := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) L)
  apply (div_le_iff₀ (show (0:ℝ)<10^10*L by positivity)).mpr
  change density S N*N^2 ≤ ((shortPairs S Q (10^9*D^9) N).card:ℝ)*(10^10*(L:ℝ))
  have heq : density S N*N^2=(S.card:ℝ)*N := by rw [← hd]; ring
  rw [heq]
  nlinarith only [hz,hz',mul_nonneg (Nat.cast_nonneg (shortPairs S Q (10^9*D^9) N).card) (Nat.cast_nonneg (α:=ℝ) L)]

theorem sparse_energy_budget {S : Finset ℕ} {N D p : ℕ} (hS : S⊆Icc 1 N)
    (hn : 0<N) (hD : 2≤D) (hp : p≤4*N) (hsz : (density S N)^2*N≤10^13*(loss D:ℝ)) :
    (p:ℝ)^2*((density S N)^2/(10^14*(loss D:ℝ)))^2≤S.card/1000 := by
  let α := density S N
  let L := loss D
  let s := α^2/(10^14*(L:ℝ))
  have hL : (1:ℝ)≤L := by exact_mod_cast Nat.mul_pos (stride_pos D) (pow_pos (by omega : 0<D) 9)
  have ⟨ha,hu,hd⟩ := density_facts hS hn
  have he : (p:ℝ)≤4*N := by exact_mod_cast hp
  have hs : 0≤s := by dsimp [s]; positivity
  have hPs : (p:ℝ)*s≤1 := by
    dsimp [s]; rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right he (sq_nonneg α)
    change α^2*N≤10^13*(L:ℝ) at hsz
    nlinarith only [hh,hsz,hL]
  have hPs' : (p:ℝ)*s≤S.card/1000 := by
    dsimp [s]; rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right he (sq_nonneg α)
    have hα₂ : α^2≤α := by nlinarith only [mul_nonneg ha (sub_nonneg.mpr hu)]
    have hx := mul_le_mul_of_nonneg_left hα₂ (Nat.cast_nonneg (α:=ℝ) N)
    have hx' := mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) S.card)
    change (N:ℝ)*α=S.card at hd
    nlinarith only [hh,hx,hd,hx',Nat.cast_nonneg (α:=ℝ) S.card]
  change (p:ℝ)^2*s^2≤_
  have hh := mul_le_mul_of_nonneg_right hPs (mul_nonneg (Nat.cast_nonneg p) hs)
  nlinarith only [hh,hPs']

/-- The lower bound on N is independent of the density of the given set. -/
theorem density_free_alternative (S : Finset ℕ) (N D : ℕ) (hS : S⊆Icc 1 N)
    (hD : 2≤D) (hbase : 10^13*loss D≤N) :
    (density S N)^3*N^2/(10^12*(loss D:ℝ)) ≤ (shortPairs S (stride D) (10^9*D^9) N).card ∨
    ∀ p (hp : p.Prime), 2*N<p → p<4*N →
      witness S N D p hp (density S N) ((density S N)^2/(10^14*(loss D:ℝ))) := by
  by_cases hsize : 10^13*(loss D:ℝ) ≤ (density S N)^2*N
  · exact quantitative_alternative S N D hS hD hsize
  let α := density S N
  let L := loss D
  have hL : 0<L := Nat.mul_pos (stride_pos _) (pow_pos (by omega : 0<D) 9)
  have hn : 0<N := by change 10^13*L≤N at hbase; omega
  have ⟨ha,hu,_⟩ := density_facts hS hn
  by_cases ht : α^3*N^2/(10^12*(L:ℝ)) ≤ (shortPairs S (stride D) (10^9*D^9) N).card
  · exact Or.inl ht
  right
  intro p hp hNp hpN
  by_contra hw
  have he := sparse_energy_budget hS hn hD hpN.le (le_of_not_ge hsize)
  have hr := rich_if_no_witness hS hD hp hNp hpN hbase (by positivity) he hw
  apply ht
  apply le_trans _ (size_free_count hS hD hbase hr)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hα₂ : α^2≤1^2 := by gcongr
  have hz := mul_le_mul_of_nonneg_right hα₂ (show 0≤α*(N:ℝ)^2*(L:ℝ) by positivity)
  change α^3*N^2*(10^10*(L:ℝ)) ≤ α*N^2*(10^12*(L:ℝ))
  nlinarith only [hz,show 0≤α*(N:ℝ)^2*(L:ℝ) by positivity]

end Erdos142Ambient
