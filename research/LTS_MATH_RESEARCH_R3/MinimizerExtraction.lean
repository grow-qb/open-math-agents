import MinimizerCoordinates
import Mathlib.Combinatorics.Additive.AP.Three.Defs

namespace LTS142.Minimizers
open Finset LTS142.Rounding
theorem vertex_deletion {S : Finset ℕ} {N : ℕ} (hN : ∀ x∈S, x≤N) :
    S.card≤addRothNumber S+(AP N S).card := by
  let D := (AP N S).image Prod.fst
  let B := S\D
  have free : ThreeAPFree (B : Set ℕ) := by
    intro x hx y hy z hz eq
    have hx' := mem_sdiff.mp (show x∈S\D from hx)
    have hy' := mem_sdiff.mp (show y∈S\D from hy)
    have hz' := mem_sdiff.mp (show z∈S\D from hz)
    have kill {a b c : ℕ} (ha : a∈S) (hb : b∈S) (hc : c∈S) (lt : a<b) (he : a+c=b+b) : a∈D := by
      let d := b-a
      have hm : a+d=b := by dsimp [d]; omega
      have hl : a+2*d=c := by omega
      exact mem_image.mpr ⟨(a,d),ap_mem.mpr ⟨ha,⟨by dsimp [d]; omega,by have := hN b hb; dsimp [d]; omega⟩,
        hm.symm ▸ hb,hl.symm ▸ hc⟩,rfl⟩
    by_cases le : x<y
    · exact False.elim (hx'.2 (kill hx'.1 hy'.1 hz'.1 le eq))
    · by_contra n; exact hz'.2 (kill hz'.1 hy'.1 hx'.1 (by omega) (by omega))
  have b := free.le_addRothNumber (show B⊆S from sdiff_subset)
  have hcard := card_sdiff_add_card_inter S D
  change B.card+(S ∩ D).card=S.card at hcard
  have hdel := (card_le_card (inter_subset_right (s₁:=S) (s₂:=D))).trans (card_image_le (s:=AP N S) (f:=Prod.fst))
  omega

theorem roth_alteration {S : Finset ℕ} {N : ℕ} (hN : ∀ x∈S, x≤N) {q : ℝ} (hq : 0≤q ∧ q≤1) :
    q*S.card≤(addRothNumber S:ℝ)+q^3*(AP N S).card := by
  classical
  let g (i : S) := 2*q-1
  have hg (i : S) : |g i|≤1 := by dsimp [g]; rw [abs_le]; constructor <;> linarith only [hq.1,hq.2]
  have hp (ω : S → Bool) : population (fun i => bit (ω i))≤(addRothNumber S:ℝ)+
        edges (univ : Finset (AP N S)) edge (fun i => bit (ω i)) := by
    rw [pop_keep,edge_keep]
    have H := vertex_deletion (S:=keep ω) (fun x hx => hN x (keep_sub ω hx))
    have rel := addRothNumber.mono (keep_sub ω)
    exact_mod_cast (show (keep ω).card ≤ addRothNumber S+(AP N (keep ω)).card by omega)
  have total := avg_mono hg hp
  have px : avg g (fun ω => population (fun i => bit (ω i)))=q*S.card := by
    change avg g (fun ω => ∑ i, bit (ω i))=_
    rw [avg_sum]
    have row (i : S) : avg g (fun ω => bit (ω i))=q := by
      simpa [g] using expected_product (fun _ : S => q) {i}
    simp [row,mul_comm]
  have py : avg g (fun ω => edges (univ : Finset (AP N S)) edge (fun i => bit (ω i)))=
      q^3*(AP N S).card := by
    change avg g (fun ω => ∑ j : AP N S, ∏ i∈edge j, bit (ω i))=_
    rw [avg_sum]
    have row (j : AP N S) : (avg g fun ω => ∏ i∈edge j, bit (ω i))=q^3 := by
      calc _ = ∏ i∈edge j, (fun _ : S => q) i := expected_product _ _
           _ = _ := by rw [prod_edge]; ring
    simp [row,mul_comm]
  have split {F G : (S → Bool) → ℝ} : avg g (fun ω => F ω+G ω)=avg g F+avg g G := by
    simp only [avg,mul_add,sum_add_distrib]
  rw [px,split,avg_const,py] at total; exact total

theorem extraction_twenty_six {S : Finset ℕ} {N : ℕ} (hN : ∀ x∈S, x≤N) (ht : (AP N S).card≤96*S.card) :
    S.card≤26*addRothNumber S := by
  have h := roth_alteration hN (q:=(1/18:ℝ)) (by norm_num)
  have h' : ((AP N S).card:ℝ)≤96*(S.card:ℝ) := by exact_mod_cast ht
  have bound : (S.card:ℝ)≤26*(addRothNumber S:ℝ) := by linarith only [h,h',show (0:ℝ)≤S.card by positivity]
  exact_mod_cast bound
end LTS142.Minimizers
