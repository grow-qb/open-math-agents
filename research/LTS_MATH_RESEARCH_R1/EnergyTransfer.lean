import ModelCloseness
import SpectralModel

namespace Erdos142Window
open Finset Erdos142Direct Erdos142Fourier Erdos142Arcs
variable {p N D Q m m₀ : ℕ} [NeZero p]

theorem model_shift (χ : Character p) (sc : ScaleFacts N D Q p m m₀)
    (hD : 2≤D) (hp : p.Prime) (hpN : p≤4*N) (hN : N<p)
    (hQ : ∀ d, 1≤d → d≤D → d∣Q) (hgen : ‖χ.val 1-1‖ ≤ 16/(p:ℝ))
    (hm₀ : m₀=N/D^4) (c : ZMod p → ℂ) (α : ℝ) (ha : 0≤α) (hc : ∀ j, ‖c j‖≤α)
    (i j : Fin m) (x : ZMod p) (n : ℕ) (hn : n≤2) :
    let M := smoothModel χ (interval p N) α (low (modes D m₀) c)
    |M (x+(n:ZMod p)*(grid p m Q i-grid p m Q j))-M x| ≤
      if x∈badCenters N (2*Q*m) then 2*α else α/1000 := by
  let y := x+(n:ZMod p)*(grid p m Q i-grid p m Q j)
  have hv := window_oscillation χ sc hD hp hpN hQ hgen hm₀ c α ha hc x i j j j n hn
  simp only [sub_self,add_zero] at hv
  have hr := (Complex.abs_re_le_norm _).trans hv
  rw [Complex.sub_re] at hr
  let I := interval p N
  have hb : |α*ind I y-α*ind I x| ≤ (if x∈badCenters N (2*Q*m) then α else 0) := by
    by_cases hx : x∈badCenters N (2*Q*m)
    · rw [if_pos hx]; unfold ind; split <;> split <;> simp [abs_of_nonneg ha,ha]
    · rw [if_neg hx]
      have he : ind I y=ind I x := baseline_grid hp.one_lt hN hx i j n hn
      rw [he,sub_self,abs_zero]
  dsimp only [smoothModel]
  rw [show ∀ b g d f : ℝ, b+g-(d+f)=(b-d)+(g-f) by intros; ring]
  apply (abs_add_le ..).trans
  apply (add_le_add hb hr).trans
  by_cases h : x∈badCenters N (2*Q*m) <;> simp [h] <;> linarith

theorem square_edge_budget (bad : Finset (ZMod p)) {α δ : ℝ} (ha : 0≤α) (hu : α≤1)
    (hd : α≤4*δ) (hc : (bad.card:ℝ)≤6/10^9*p) :
    (∑ x : ZMod p, (if x∈bad then 2*α else α/1000)^2) ≤ (p:ℝ)*δ/1000 := by
  have h (x : ZMod p) : (if x∈bad then 2*α else α/1000)^2 ≤
      (α/1000)^2+ind bad x*(2*α)^2 := by
    by_cases hx : x∈bad <;> simp [ind,hx,sq_nonneg]
  have hs := sum_le_sum (s:=univ) fun x _ => h x
  simp only [sum_add_distrib,← sum_mul,sum_ind,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hs
  have hz := mul_le_mul_of_nonneg_right hc (sq_nonneg (2*α))
  have hα₂ : α^2 ≤ α := by nlinarith only [mul_nonneg ha (sub_nonneg.mpr hu)]
  have hx := mul_le_mul_of_nonneg_left (hα₂.trans hd) (Nat.cast_nonneg p : 0≤(p:ℝ))
  have hδ : 0≤δ := by linarith
  nlinarith only [hs,hz,hx,mul_nonneg (Nat.cast_nonneg p) hδ]

theorem residual_energy (χ : Character p) (a M : ZMod p → ℝ) (c : ZMod p → ℂ) (s : ℝ)
    (hc : ∀ j, ‖c j‖≤s) (hid : ∀ x, ((a x-M x:ℝ):ℂ)=wave χ c x) :
    (∑ x, (a x-M x)^2) ≤ (p:ℝ)^2*s^2 := by
  have hE := energy χ c
  simp only [← hid,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hE
  have h (j) : ‖c j‖^2≤s^2 := by gcongr; exact hc j
  have hh := sum_le_sum (s:=univ) fun j _ => h j
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hh
  rw [hE]
  calc _ ≤ (p:ℝ)*(p*s^2) := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
       _ = _ := by ring

theorem translation_defect (a M E : ZMod p → ℝ) (t : ZMod p) (δ : ℝ)
    (hres : (∑ x, (a x-M x)^2) ≤ (p:ℝ)*δ/1000)
    (hedge : (∑ x, (E x)^2) ≤ (p:ℝ)*δ/1000)
    (hvar : ∀ x, |M (x+t)-M x|≤E x) :
    (∑ x, (a x-a (x+t))^2) ≤ 9*((p:ℝ)*δ)/1000 := by
  let h := fun x => a x-M x
  have hs (x) : (a x-a (x+t))^2 ≤ 3*((h x)^2+(h (x+t))^2+(E x)^2) := by
    have hv : (M (x+t)-M x)^2≤(E x)^2 := by
      rw [← sq_abs (M (x+t)-M x)]; gcongr; exact hvar x
    dsimp [h]
    nlinarith only [hv,sq_nonneg ((a x-M x)+(a (x+t)-M (x+t))),
      sq_nonneg ((a x-M x)+(M (x+t)-M x)),sq_nonneg ((a (x+t)-M (x+t))-(M (x+t)-M x))]
  have hh := sum_le_sum (s:=univ) fun x _ => hs x
  simp only [← mul_sum,sum_add_distrib] at hh
  have he : ∑ x, (h (x+t))^2 = ∑ x, (h x)^2 := Equiv.sum_comp (Equiv.addRight _) (fun x => (h x)^2)
  rw [he] at hh
  change (∑ x, (h x)^2)≤_ at hres
  linarith only [hh,hres,hedge]

theorem triple_of_defect (A : Finset (ZMod p)) (d : ZMod p) (δ : ℝ)
    (hcard : (A.card:ℝ)=(p:ℝ)*δ)
    (h : ∀ t∈({d,2*d}:Finset (ZMod p)),
      (∑ x, (ind A x-ind A (x+t))^2) ≤ 9*((p:ℝ)*δ)/1000) :
    9*((A.card:ℝ))/10 ≤ ∑ x, ind A x*ind A (x+d)*ind A (x+2*d) := by
  have hloc (x) : ind A x-(ind A x-ind A (x+d))^2-(ind A x-ind A (x+2*d))^2 ≤
      ind A x*ind A (x+d)*ind A (x+2*d) := by
    unfold ind; split <;> split <;> split <;> norm_num
  have hh := sum_le_sum (s:=univ) fun x _ => hloc x
  simp only [sum_sub_distrib,sum_ind] at hh
  have h₁ := h d (by simp)
  have h₂ := h (2*d) (by simp)
  nlinarith only [hh,h₁,h₂,hcard,Nat.cast_nonneg (α:=ℝ) A.card]

end Erdos142Window
