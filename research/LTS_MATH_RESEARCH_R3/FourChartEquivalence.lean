import FourResiduePattern
import ChartThreshold
namespace LTS142.Charts
open Finset LTS142.Gap LTS142.Rulers LTS142.ScaleLoss

def GlobalComparison : Prop := ∃ C : ℕ, ∀ N : ℕ, 0<N → (extrem 4 N)^3≤C*N*(extrem 3 N)^2

def FourChartHyp : Prop := ∃ p K : ℕ, 2≤p ∧ ∀ (M : ℕ) (B : Fin 4 → Finset ℕ), 0<M →
    (∀ j, B j⊆range M ∧ (p-1)*extrem 4 M≤p*(B j).card ∧
      ∀ u d, 0<d → ¬∀ k<4, u+k*d∈B j) → mixedFree B →
    4*M≤(∑ j, (B j).card)^2 → (∑ j, (B j).card)^3≤K*(4*M)*(extrem 3 (4*M))^2

theorem four_chart_of_global (G : GlobalComparison) : FourChartHyp := by
  obtain ⟨C,all⟩:=G; refine ⟨2,C,by decide,?_⟩
  intro M B hm facts mix _
  have cap := length_cap (combine_sub (fun j => (facts j).1)) (combine_free B mix (fun j => (facts j).2.2))
  rw [combine_card] at cap
  exact (Nat.pow_le_pow_left cap 3).trans (all _ (by omega))

theorem regular_comparison {p K j : ℕ} (hp : 2≤p) (hj : 128≤j)
    (grid : ∀ (M : ℕ) (B : Fin 4 → Finset ℕ), 0<M →
      (∀ i, B i⊆range M ∧ (p-1)*extrem 4 M≤p*(B i).card ∧ ∀ u d, 0<d → ¬∀ k<4,u+k*d∈B i) →
      mixedFree B → 4*M≤(∑ i, (B i).card)^2 → (∑ i,(B i).card)^3≤K*(4*M)*(extrem 3 (4*M))^2)
    (reg : chartScale {4} 2 p j) :
    (extrem 4 (2^(j+2)))^3≤K*2^(j+2)*(extrem 3 (2^(j+2)))^2 := by
  let M := 2^j
  let X := 2^(j+2)
  have fact : 4*M=X := by dsimp [M,X]; rw [pow_add]; ring
  obtain ⟨A,sub,free,top,_⟩ := Erdos142Ambient.official_extremizer (N:=X) (by dsimp [X]; positivity) (show 0<3 by decide)
  change (A:Set ℕ).IsAPOfLengthFree 4 at free
  change A.card=extrem 4 X at top
  let B (i : Fin 4) := band A 4 M i
  have total : (∑ i, (B i).card)=extrem 4 X := (band_total _ (fact.symm ▸ sub)).trans top
  have full : ∀ i : Fin 4, (p-1)*extrem 4 M≤p*(B i).card := by
    apply all_residues (by decide : 2≤4) (show 1≤p by omega) sub free top
    exact reg 4 (mem_singleton_self _)
  have result := grid M B (by dsimp [M]; positivity)
    (fun i => ⟨filter_subset _ _,full i,band_free (by decide : 2≤4) (by decide : 0<4) free i⟩)
    (mixed_of_free free) (by rw [total,fact]; exact square_large (by decide : 3≤4) (by omega))
  rw [total,fact] at result; exact result

theorem global_of_four_chart (H : FourChartHyp) : GlobalComparison := by
  obtain ⟨p,K,hp,grid⟩:=H
  let B := 130+window {4} 2 p
  refine ⟨K*(2^B)^3,?_⟩
  intro N hn
  let a := Nat.log 2 N
  obtain ⟨t,ht,reg⟩ := regular_in_every_window {4} (by intro k hk; have eq := mem_singleton.mp hk; omega) 2 p (by omega) (a+128)
  let j := a+128+t
  let b := 130+t
  have jh : 128≤j := by dsimp [j]; omega
  have bound := regular_comparison hp jh grid reg
  have eq : j+2=a+b := by dsimp [j,b]; omega
  rw [eq,pow_add] at bound
  have lo : 2^a≤N := Nat.pow_log_le_self 2 hn.ne'
  have up : N≤2^a*2^b := by
    have z := Nat.lt_pow_succ_log_self (by decide : 1<2) N
    apply z.le.trans
    rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by change a+1≤a+b; dsimp [b]; omega)
  have factor : 2^b≤2^B := Nat.pow_le_pow_right (by decide) (by dsimp [B,b]; omega)
  have r4 := scale_mono (by decide : 2≤4) hn up
  have r3 : extrem 3 (2^a*2^b)≤2^B*extrem 3 N := by
    rw [Nat.mul_comm]; apply (ratio_height (by decide : 2≤3) (by positivity : 0<2^a) b).trans
    exact Nat.mul_le_mul factor (scale_mono (by decide) (by positivity) lo)
  have right := Nat.mul_le_mul (Nat.mul_le_mul_left K (Nat.mul_le_mul lo factor)) (Nat.pow_le_pow_left r3 2)
  exact (Nat.pow_le_pow_left r4 3).trans (bound.trans (right.trans_eq (by ring)))

theorem four_chart_iff_global : FourChartHyp ↔ GlobalComparison := ⟨global_of_four_chart,four_chart_of_global⟩
end LTS142.Charts
