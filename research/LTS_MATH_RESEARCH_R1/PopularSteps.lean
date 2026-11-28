import DisjointSteps

namespace Erdos142Ambient
open Finset Erdos142Window

noncomputable def goodSteps (S : Finset ℕ) (Q K : ℕ) (u : ℝ) :=
  (range K).filter fun e => u≤((starts S (Q*(e+1))).card:ℝ)

theorem sum_starts_budget (S : Finset ℕ) (Q K : ℕ) (u b : ℝ) (hu : 0≤u)
    (hb : ∀ e∈range K, ((starts S (Q*(e+1))).card:ℝ)≤b) :
    (∑ e ∈ range K, ((starts S (Q*(e+1))).card:ℝ)) ≤
      (K:ℝ)*u + ((goodSteps S Q K u).card:ℝ)*b := by
  have h (e) (he : e∈range K) :
      ((starts S (Q*(e+1))).card:ℝ) ≤ u+(if e∈goodSteps S Q K u then b else 0) := by
    by_cases hg : e∈goodSteps S Q K u
    · rw [if_pos hg]; linarith only [hb e he,hu]
    · rw [if_neg hg,add_zero]
      exact le_of_lt (lt_of_not_ge fun hh => hg (mem_filter.mpr ⟨he,hh⟩))
  apply (sum_le_sum h).trans
  rw [sum_add_distrib]
  simp only [sum_const,card_range,nsmul_eq_mul]
  have hh : ∑ e ∈ range K, (if e∈goodSteps S Q K u then b else 0) =
      ((goodSteps S Q K u).card:ℝ)*b := by
    rw [← sum_filter]
    have he : (range K).filter (· ∈ goodSteps S Q K u) = goodSteps S Q K u := by
      ext a; simp only [mem_filter]; exact ⟨And.right,fun hh => ⟨(mem_filter.mp hh).1,hh⟩⟩
    rw [he]; simp
  rw [hh]

theorem count_yields_many {S : Finset ℕ} {N D : ℕ} (hD : 2≤D) (hN : 0<N)
    (hS : S⊆Icc 1 N) (h4 : FourFree S) (hα : 0<density S N)
    (hcount : (density S N)^3*N^2/(10^12*(loss D:ℝ)) ≤ (shortPairs S (stride D) (10^9*D^9) N).card) :
    let K := N/(10^9*loss D)
    let α := density S N
    3*α^2*K/4000 ≤ ((goodSteps S (stride D) K (α^3*N/4000)).card:ℝ) := by
  let Q := stride D
  let B := 10^9*D^9
  let L := loss D
  let K := N/(10^9*L)
  let α := density S N
  let u := α^3*N/4000
  let G := goodSteps S Q K u
  have hQ : 0<Q := stride_pos D
  have hB : 0<B := Nat.mul_pos (by decide) (pow_pos (by omega : 0<D) _)
  have hL : 0<(L:ℝ) := by exact_mod_cast Nat.mul_pos hQ (pow_pos (by omega : 0<D) 9)
  have hα' : 0<α := hα
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have he : B*Q=10^9*L := by dsimp [B,Q,L,loss]; ring
  have hK : 10^9*L*K≤N := Nat.mul_div_le _ _
  have hKr : 10^9*(L:ℝ)*K≤N := by exact_mod_cast hK
  have hprod := mul_le_mul_of_nonneg_right hKr (show 0≤α^3*N by positivity)
  have hT : α^3*N^2 ≤ ((shortPairs S Q B N).card:ℝ)*(10^12*(L:ℝ)) :=
    (div_le_iff₀ (by positivity)).mp hcount
  have hl : α^3*N*K/1000 ≤ ((shortPairs S Q B N).card:ℝ) := by
    apply le_of_mul_le_mul_left (a:=(10:ℝ)^12*L) _ (by positivity)
    nlinarith only [hprod,hT]
  have hf := shortPairs_card S hQ hB N
  rw [he] at hf
  have hsum : ((shortPairs S Q B N).card:ℝ) =
      2*∑ e ∈ range K, ((starts S (Q*(e+1))).card:ℝ) := by exact_mod_cast hf
  have hd : (N:ℝ)*α=S.card := (density_facts hS hN).2.2
  have hb (e : ℕ) (_ : e∈range K) : ((starts S (Q*(e+1))).card:ℝ) ≤ (N:ℝ)*α/3 := by
    have hx := three_mul_starts_le h4 (show 0<Q*(e+1) by positivity)
    have hr : 3*((starts S (Q*(e+1))).card:ℝ) ≤ S.card := by exact_mod_cast hx
    linarith only [hd,hr]
  have hs := sum_starts_budget S Q K u ((N:ℝ)*α/3) (by dsimp [u]; positivity) hb
  change (∑ e ∈ range K, ((starts S (Q*(e+1))).card:ℝ)) ≤ (K:ℝ)*(α^3*N/4000)+(G.card:ℝ)*((N:ℝ)*α/3) at hs
  change 3*α^2*K/4000 ≤ (G.card:ℝ)
  apply le_of_mul_le_mul_left (a:=(N:ℝ)*α) _ (by positivity)
  nlinarith only [hl,hsum,hs]

/-- Either many short positive multiples of Q carry matchings of triples
in the four-free set, or every ambient prime has the minor-arc witness. -/
theorem matching_alternative (S : Finset ℕ) (N D : ℕ) (hS : S⊆Icc 1 N)
    (hD : 2≤D) (h4 : FourFree S) (hsz : 10^13*(loss D:ℝ) ≤ (density S N)^2*N) :
    let α := density S N
    let K := N/(10^9*loss D)
    3*α^2*K/4000 ≤ ((goodSteps S (stride D) K (α^3*N/4000)).card:ℝ) ∨
      ∀ p (hp : p.Prime), 2*N<p → p<4*N → witness S N D p hp α (α^2/(10^14*(loss D:ℝ))) := by
  rcases quantitative_alternative S N D hS hD hsz with h|h
  · left
    have hL : 0<(loss D:ℝ) := by exact_mod_cast Nat.mul_pos (stride_pos D) (pow_pos (by omega : 0<D) 9)
    have hh : 0<(density S N)^2*N := (show 0<10^13*(loss D:ℝ) by positivity).trans_le hsz
    have hn : 0<N := by
      by_contra! hN
      have he : N=0 := by omega
      simp [he] at hh
    have ha : 0<density S N := by
      rcases (density_facts hS hn).1.eq_or_lt with he|he
      · simp [← he] at hh
      · exact he
    exact count_yields_many hD hn hS h4 ha h
  · exact Or.inr h

end Erdos142Ambient
