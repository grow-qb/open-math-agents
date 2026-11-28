import WindowVariation
import WindowAverage

namespace Erdos142Window
open Finset Erdos142Fourier Erdos142Direct Erdos142Arcs
variable {p N D Q m m₀ : ℕ} [NeZero p]

noncomputable def smoothModel (χ : Character p) (I : Finset (ZMod p))
    (α : ℝ) (c : ZMod p → ℂ) (x : ZMod p) :=
  α*ind I x + (wave χ c x).re

theorem smooth_close (χ : Character p) (sc : ScaleFacts N D Q p m m₀)
    (hD : 2≤D) (hp : p.Prime) (hpN : p≤4*N) (hN : N<p)
    (hQ : ∀ d, 1≤d → d≤D → d∣Q) (hgen : ‖χ.val 1-1‖ ≤ 16/(p:ℝ))
    (hm₀ : m₀=N/D^4) (c h : ZMod p → ℂ) (a : ZMod p → ℝ) (α s : ℝ)
    (ha : 0≤α) (hc : ∀ j, ‖c j‖≤α) (hh : ∀ j, ‖h j‖≤s)
    (hres : s*(p*m) ≤ (m:ℝ)^2*(α/10000))
    (hv : Function.Injective (grid p m Q))
    (hid : ∀ x, ((a x-smoothModel χ (interval p N) α (low (modes D m₀) c) x:ℝ):ℂ)=wave χ h x)
    (i j : Fin m) (x : ZMod p) (n : ℕ) (hn : n≤2) :
    |smoothModel χ (interval p N) α (low (modes D m₀) c)
      (x+(n:ZMod p)*(grid p m Q i-grid p m Q j))-average (grid p m Q) a x| ≤
      if x∈badCenters N (2*Q*m) then 2*α else α/1000 := by
  let v := grid p m Q
  let M := smoothModel χ (interval p N) α (low (modes D m₀) c)
  let t := (n:ZMod p)*(v i-v j)
  let E : ℝ := if x∈badCenters N (2*Q*m) then α else 0
  have osc (r k : Fin m) : |M (x+t)-M (x+(v r-v k))| ≤ E+α/10^6 := by
    have hh₁ := window_oscillation χ sc hD hp hpN hQ hgen hm₀ c α ha hc x i j r k n hn
    have hreal := (Complex.abs_re_le_norm _).trans hh₁
    rw [Complex.sub_re] at hreal
    have hb : |α*ind (interval p N) (x+t)-α*ind (interval p N) (x+(v r-v k))| ≤ E := by
      by_cases hx : x∈badCenters N (2*Q*m)
      · simp only [E,if_pos hx]
        unfold ind
        split <;> split <;> simp [abs_of_nonneg ha,ha]
      · have h₁ := baseline_grid hp.one_lt hN hx i j n hn
        have h₂ := baseline_grid hp.one_lt hN hx r k 1 (by decide)
        simp only [Nat.cast_one,one_mul] at h₂
        change |α*ind _ (x+(n:ZMod p)*(grid p m Q i-grid p m Q j))-α*ind _ (x+(grid p m Q r-grid p m Q k))| ≤ _
        rw [h₁,h₂,sub_self,abs_zero]; simp [E,hx]
    dsimp only [M,smoothModel]
    rw [show ∀ b d g f : ℝ, b+g-(d+f)=(b-d)+(g-f) by intros; ring]
    exact (abs_add_le ..).trans (add_le_add hb hreal)
  have hsum := (window_residual χ v hv a M h s hh hid x).trans hres
  have result := close_to_average sc.mpos v a M x t (E+α/10^6) (α/10000) osc hsum
  apply result.trans
  by_cases hx : x∈badCenters N (2*Q*m) <;> simp only [E,if_pos,if_neg,hx,not_false_eq_true] <;> linarith

end Erdos142Window
