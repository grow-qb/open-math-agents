import MinimizerExtraction

namespace LTS142.Minimizers
open Finset LTS142.Rounding
variable {N : ℕ} {S : Finset ℕ}

theorem weighted_alteration (hN : ∀ x∈S, x≤N) (w : S → ℝ) (hw : ∀ i, 0≤w i ∧ w i≤1) :
    population w≤(addRothNumber S:ℝ)+edges (univ : Finset (AP N S)) edge w := by
  let g (i : S) := 2*w i-1
  have hg (i : S) : |g i|≤1 := by dsimp [g]; rw [abs_le]; constructor <;> linarith only [(hw i).1,(hw i).2]
  have hp (ω : S → Bool) : population (fun i => bit (ω i))≤(addRothNumber S:ℝ)+
      edges (univ : Finset (AP N S)) edge (fun i => bit (ω i)) := by
    rw [pop_keep,edge_keep]
    have h := vertex_deletion (S:=keep ω) (fun x hx => hN x (keep_sub ω hx))
    have b := addRothNumber.mono (keep_sub ω)
    exact_mod_cast (show (keep ω).card≤addRothNumber S+(AP N (keep ω)).card by omega)
  have total := avg_mono hg hp
  have px : avg g (fun ω => population (fun i => bit (ω i)))=population w := by
    change avg g (fun ω => ∑ i, bit (ω i))=_; rw [avg_sum]
    exact sum_congr rfl (fun i _ => by simpa [g] using expected_product w {i})
  have py : avg g (fun ω => edges (univ : Finset (AP N S)) edge (fun i => bit (ω i)))=edges univ (@edge N S) w := by
    change avg g (fun ω => ∑ j : AP N S, ∏ i∈edge j, bit (ω i))=_; rw [avg_sum]
    exact sum_congr rfl (fun j _ => expected_product w (edge j))
  have split {F G : (S → Bool) → ℝ} : avg g (fun ω => F ω+G ω)=avg g F+avg g G := by
    simp only [avg,mul_add,sum_add_distrib]
  rw [px,split,avg_const,py] at total; exact total

noncomputable def diagonal (w : S → ℝ) := ∑ i, (w i)^3
noncomputable def cubic (N : ℕ) {S : Finset ℕ} (w : S → ℝ) := 4*diagonal w+27*edges univ (@edge N S) w

theorem cap_scalar {x : ℝ} (hx : 0≤x) : 27*x≤27*min 1 x+4*x^3 := by
  rcases le_total x 1 with h|h
  · rw [min_eq_right h]; linarith only [pow_nonneg hx 3]
  · rw [min_eq_left h]
    nlinarith only [mul_nonneg (sq_nonneg (2*x-3)) (show 0≤x+3 by linarith only [hx])]

theorem scaled_independence (hN : ∀ x∈S, x≤N) (w : S → ℝ) (hw : ∀ i, 0≤w i)
    {r : ℝ} (hr : 0≤r) :
    27*r*population w≤27*(addRothNumber S:ℝ)+r^3*cubic N w := by
  let q (i : S) := min 1 (r*w i)
  have hq (i : S) : 0≤q i ∧ q i≤1 := ⟨le_min (by norm_num) (mul_nonneg hr (hw i)),min_le_left _ _⟩
  have clip := sum_le_sum (s:=(univ : Finset S)) (fun i _ => cap_scalar (mul_nonneg hr (hw i)))
  simp only [mul_pow,sum_add_distrib,←mul_sum] at clip
  change 27*(r*population w)≤27*population q+4*(r^3*diagonal w) at clip
  have hc : edges univ (@edge N S) q≤r^3*edges univ (@edge N S) w := by
    unfold edges; rw [mul_sum]; apply sum_le_sum; intro j _
    rw [prod_edge,prod_edge]
    have m (i : S) : q i≤r*w i := min_le_right _ _
    have z := mul_le_mul (mul_le_mul (m (start j)) (m (mid j)) (hq _).1 (mul_nonneg hr (hw _)))
      (m (last j)) (hq _).1 (mul_nonneg (mul_nonneg hr (hw _)) (mul_nonneg hr (hw _)))
    exact z.trans_eq (by ring)
  have alter := weighted_alteration hN q hq
  unfold cubic; linarith only [clip,alter,hc,show r^3*(4*diagonal w+27*edges univ (@edge N S) w)=
    4*(r^3*diagonal w)+27*(r^3*edges univ (@edge N S) w) by ring,
    show 27*r*population w=27*(r*population w) by ring]

theorem cubic_simplex_bound (hN : ∀ x∈S, x≤N) (w : S → ℝ) (hw : ∀ i, 0≤w i)
    (sum_one : population w=1) : 4≤(addRothNumber S:ℝ)^2*cubic N w := by
  have existsVertex : S.Nonempty := by
    by_contra! emp
    subst S; simpa [population] using sum_one
  obtain ⟨i,hi⟩ := existsVertex
  have βpos : (0:ℝ)<addRothNumber S := by
    have single : ThreeAPFree (({i}:Finset ℕ):Set ℕ) := by simpa using threeAPFree_singleton i
    have z := single.le_addRothNumber (show ({i}:Finset ℕ)⊆S by simpa using hi)
    exact_mod_cast (show 0<addRothNumber S by simp only [card_singleton] at z; omega)
  let b : ℝ := addRothNumber S
  have h := scaled_independence hN w hw (r:=3*b/2) (by dsimp [b]; positivity)
  rw [sum_one,mul_one] at h
  change 27*(3*b/2)≤27*b+(3*b/2)^3*cubic N w at h
  change 4≤b^2*cubic N w
  apply le_of_mul_le_mul_left (a:=b) _ βpos
  nlinarith only [h]

end LTS142.Minimizers
