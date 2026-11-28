import ScaleFacts

namespace Erdos142Window
open Finset Erdos142Fourier Erdos142Arcs Erdos142Direct
variable {p N D Q m m₀ : ℕ} [NeZero p]

omit [NeZero p] in
theorem grid_shift (i j : Fin m) (n : ℕ) :
    (n:ZMod p)*(grid p m Q i-grid p m Q j) =
      (Q:ZMod p)*(((n:ℤ)*((i.val:ℤ)-j.val):ℤ):ZMod p) := by
  unfold grid; push_cast; ring

theorem window_oscillation (χ : Character p) (sc : ScaleFacts N D Q p m m₀)
    (hD : 2≤D) (hp : p.Prime) (hpN : p≤4*N)
    (hQ : ∀ d, 1≤d → d≤D → d∣Q) (hgen : ‖χ.val 1-1‖ ≤ 16/(p:ℝ))
    (hm₀ : m₀ = N/D^4) (c : ZMod p → ℂ) (α : ℝ) (hα : 0≤α) (hc : ∀ k, ‖c k‖≤α)
    (x : ZMod p) (i j r s : Fin m) (n : ℕ) (hn : n≤2) :
    ‖wave χ (low (modes D m₀) c) (x+(n:ZMod p)*(grid p m Q i-grid p m Q j)) -
      wave χ (low (modes D m₀) c) (x+(grid p m Q r-grid p m Q s))‖ ≤ α/10^6 := by
  let U := modes (p := p) D m₀
  let t := (n:ℤ)*((i.val:ℤ)-(j.val:ℤ))
  let u := (r.val:ℤ)-(s.val:ℤ)
  have hmajor (k) (hk : k∈U) := major_generator χ sc.width_pos hQ hgen hk
  have hvar := stride_variation χ U c Q α (8*Q/(m₀:ℝ)) hα (fun k _ => hc k) hmajor x t u
  have he : grid p m Q r-grid p m Q s = (Q:ZMod p)*(u:ZMod p) := by dsimp [grid,u]; push_cast; ring
  rw [grid_shift,he]
  apply hvar.trans
  have hU : (U.card:ℝ) ≤ 9*(D:ℝ)^5 := by
    dsimp [U]; rw [hm₀]; exact_mod_cast ambient_modes_card D N hp sc.dltp (by omega) sc.d4le hpN
  have ht : ((t-u).natAbs:ℝ) ≤ 3*(m:ℝ) := by
    have hh : (t-u).natAbs ≤ 3*m := small_indices i j r s n hn
    exact_mod_cast hh
  have h₀ : 0<(m₀:ℝ) := by exact_mod_cast sc.width_pos
  calc
    _ ≤ 9*(D:ℝ)^5*α*(3*m)*(8*Q/(m₀:ℝ)) := by gcongr
    _ ≤ _ := by
      apply oscillation_constants (N := (N:ℝ)) (by exact_mod_cast (show 0<D by omega)) h₀ hα
      · have hstep : 10^9*Q*D^9*m ≤ N := by
          convert sc.step_budget using 1; ring
        exact_mod_cast hstep
      · exact_mod_cast sc.width_lower

theorem baseline_grid {x : ZMod p} (hp : 1<p) (hN : N<p)
    (hx : x∉badCenters N (2*Q*m)) (i j : Fin m) (n : ℕ) (hn : n≤2) :
    ind (interval p N) (x+(n:ZMod p)*(grid p m Q i-grid p m Q j)) = ind (interval p N) x := by
  let e := (i.val:ℤ)-j.val
  have hi := i.isLt
  have hj := j.isLt
  have hpre : -(2*(m:ℤ)) ≤ (n:ℤ)*e ∧ (n:ℤ)*e ≤ 2*(m:ℤ) := by
    dsimp [e]
    rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with h|h|h <;> subst n <;> push_cast <;> omega
  have hl := mul_le_mul_of_nonneg_left hpre.1 (Int.natCast_nonneg Q)
  have hu := mul_le_mul_of_nonneg_left hpre.2 (Int.natCast_nonneg Q)
  have ht : -((2*Q*m:ℕ):ℤ) ≤ (Q:ℤ)*(n*e) ∧ (Q:ℤ)*(n*e) ≤ ((2*Q*m:ℕ):ℤ) := by
    push_cast; constructor <;> nlinarith only [hl,hu]
  have h := stable_baseline hp hN hx ht
  rw [grid_shift]
  unfold ind
  simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_sub,e] using
    (ite_congr (propext h) (fun _ => rfl) (fun _ => rfl) : (if x+(((Q:ℤ)*(n*e):ℤ):ZMod p) ∈ interval p N then (1:ℝ) else 0) = _)

end Erdos142Window
