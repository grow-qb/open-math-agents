import GapFrequency
import Mathlib.Combinatorics.Additive.Corner.Roth

namespace LTS142.Gap
open Finset Filter Asymptotics Topology

theorem window_variation (f : ℕ → ℕ) (hm : Monotone f) (X h : ℕ) :
    ∑ i ∈ range X, (f (i+h)-f i) ≤ h*(f (X+h)-f 0) := by
  let g (i : ℕ) := f i-f 0
  have hg : Monotone g := fun a b h => Nat.sub_le_sub_right (hm h) _
  have e (i : ℕ) : g (i+h)-g i=f (i+h)-f i := by
    have h₁ := hm (Nat.zero_le i)
    have h₂ := hm (Nat.le_add_right i h)
    dsimp [g]; omega
  simpa only [e,g] using growing_window_sum g hg X h

noncomputable def badWindow (G a X : ℕ) : Finset ℕ :=
  (range X).filter (fun i => extrem 4 (a+i)<extrem 3 (a+i)+G)

/-- Uniform in the starting point a. Subadditivity of the true Roth
number controls the total growth of r₃ on any translated interval. -/
theorem uniform_gap_bound {L G B : ℕ} (hl : 0<L) (hbudget : G+B≤extrem 4 L+1)
    (a X : ℕ) :
    B*(badWindow G a X).card≤B*(2*L+1)+2*L*extrem 3 (X+2*L) := by
  classical
  let h := 2*L
  let f (i : ℕ) := extrem 3 (a+i+1)
  have hm : Monotone f := by
    intro i j hij; apply monotone_positive 3 (by decide) (Nat.add_le_add_left hij a)
  let D := (range X).filter fun i => f i+extrem 4 L<f (i+h)+G
  have bound (i : ℕ) (hi : i∈D) : B≤f (i+h)-f i := by
    have := (mem_filter.mp hi).2; have := hm (Nat.le_add_right i h); omega
  have sumD := sum_le_sum (s:=D) (f:=fun _ => B) (g:=fun i => f (i+h)-f i) bound
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at sumD
  have sr := sum_le_sum_of_subset_of_nonneg (f:=fun i => f (i+h)-f i)
    (filter_subset _ _ : D⊆range X) (fun _ _ _ => Nat.zero_le _)
  have capped := (sumD.trans sr).trans (window_variation f hm X h)
  have var : f (X+h)-f 0≤extrem 3 (X+h) := by
    dsimp [f,extrem]
    simp only [Erdos142Ambient.official_r3_eq]
    have z := rothNumberNat_add_le (a+1) (X+h)
    rw [show a+1+(X+h)=a+(X+h)+1 by omega] at z
    omega
  have hn := capped.trans (Nat.mul_le_mul_left _ var)
  have sub : badWindow G a X⊆range (h+1) ∪ D.image (fun i => i+h+1) := by
    intro j hj; obtain ⟨hr,he⟩ := mem_filter.mp hj
    by_cases lt : j<h+1
    · exact mem_union_left _ (mem_range.mpr lt)
    · let i := j-(h+1)
      have e : i+h+1=j := by dsimp [i]; omega
      have gr := larger_from_prefix (M:=a+i+1) hl (by omega) (show 2≤3 by decide)
      change extrem 4 L+f i≤extrem 4 (h+(a+i+1)) at gr
      rw [show h+(a+i+1)=a+j by omega] at gr
      have hi : i∈D := mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hr; dsimp [i]; omega),by
        change f i+extrem 4 L<extrem 3 (a+(i+h)+1)+G
        rw [show a+(i+h)+1=a+j by omega]; omega⟩
      exact mem_union_right _ (mem_image.mpr ⟨i,hi,e⟩)
  have sz := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at sz
  have hc : (D.image (fun i => i+h+1)).card≤D.card := card_image_le
  have scale := Nat.mul_le_mul_left B (show (badWindow G a X).card≤h+1+D.card by omega)
  rw [Nat.mul_add] at scale
  change B*(badWindow G a X).card≤B*(h+1)+h*extrem 3 (X+h)
  rw [Nat.mul_comm D.card B] at hn
  omega

/-- For every fixed additive separation G, the exceptional lengths have
upper Banach density zero. This is uniform over all starting points. -/
theorem banach_gap (G : ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ a : ℕ, ((badWindow G a X).card:ℝ)≤ε*X := by
  obtain ⟨L,hl,hG⟩ := unbounded_prefix (k:=3) (by decide) G
  change G≤extrem 4 L at hG
  let h := 2*L
  have hp : (0:ℝ)<h := by dsimp [h]; positivity
  have delta : 0<ε/(4*(h:ℝ)) := by positivity
  have small := (Asymptotics.isLittleO_iff.mp rothNumberNat_isLittleO_id) delta
  rw [Filter.eventually_atTop] at small
  obtain ⟨K,hK⟩ := small
  obtain ⟨M,hM⟩ := exists_nat_gt (2*((h:ℝ)+1)/ε)
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop h,eventually_ge_atTop M] with X hx hhxm hm
  intro a
  have count := uniform_gap_bound (L:=L) (G:=G) (B:=1) hl (by omega) a X
  simp only [one_mul,extrem,Erdos142Ambient.official_r3_eq] at count
  have est := hK (X+h) (by omega)
  simp only [Real.norm_natCast] at est
  have hc : ((badWindow G a X).card:ℝ)≤(h:ℝ)+1+(h:ℝ)*(rothNumberNat (X+h):ℝ) := by exact_mod_cast count
  have hh : (h:ℝ)≤X := by exact_mod_cast hhxm
  have hm' : (M:ℝ)≤X := by exact_mod_cast hm
  have hroom := (div_lt_iff₀ he).mp (hM.trans_le hm')
  push_cast at est
  have bound := (le_div_iff₀ (show 0<4*(h:ℝ) by positivity)).mp
    (show (rothNumberNat (X+h):ℝ)≤ε*((X:ℝ)+h)/(4*h) by convert est using 1 <;> ring)
  nlinarith only [hc,bound,hroom,mul_le_mul_of_nonneg_left hh he.le]

end LTS142.Gap
