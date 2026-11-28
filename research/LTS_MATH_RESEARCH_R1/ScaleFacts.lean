import ShortFrameCount
import MajorOscillation

namespace Erdos142Window
open Erdos142Arcs Finset

def stride : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.lcm (stride n) (n+1)

theorem stride_pos (D : ℕ) : 0 < stride D := by
  induction D with
  | zero => decide
  | succ n ih => exact Nat.lcm_pos ih (by omega)

theorem dvd_stride {d D : ℕ} (hd : 1≤d) (h : d≤D) : d ∣ stride D := by
  induction D with
  | zero => omega
  | succ n ih =>
    by_cases he : d=n+1
    · subst d; exact Nat.dvd_lcm_right _ _
    · exact dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

structure ScaleFacts (N D Q p m m₀ : ℕ) : Prop where
  mpos : 0<m
  width_pos : 0<m₀
  mlep : m≤p
  dltp : D<p
  qltp : Q<p
  pbig : 8≤p
  d4le : D^4 ≤ N
  step_budget : (10^9*D^9)*(Q*m) ≤ N
  length_lower : N ≤ 2*10^9*(Q*D^9)*m
  width_lower : N ≤ 2*D^4*m₀

theorem scales {N D Q p : ℕ} (hD : 2≤D) (hQ : 0<Q) (hNp : 2*N<p)
    (hN : 10^13*(Q*D^9) ≤ N) :
    ScaleFacts N D Q p (N/(10^9*(Q*D^9))) (N/D^4) := by
  have hD9 : 0<D^9 := by positivity
  have hD4 : 0<D^4 := by positivity
  have hK : 0<10^9*(Q*D^9) := by positivity
  have hscale : 10^9*(Q*D^9)≤N := by
    calc _ ≤ 10^13*(Q*D^9) := Nat.mul_le_mul_right _ (by decide)
         _ ≤ _ := hN
  have hd49 : D^4 ≤ D^9 := Nat.pow_le_pow_right (by omega) (by decide)
  have hbase : Q*D^9 ≤ N := by omega
  have hdN : D^4≤N := hd49.trans ((Nat.le_mul_of_pos_left _ hQ).trans hbase)
  have hqN : Q≤N := (Nat.le_mul_of_pos_right _ hD9).trans hbase
  have hdDN : D≤N := by
    have hh : D^1≤D^4 := Nat.pow_le_pow_right (by omega) (by decide)
    simpa only [pow_one] using hh.trans hdN
  obtain ⟨hm,hml,hmu⟩ := floor_window hK hscale
  obtain ⟨hm₀,h₀,_⟩ := floor_window hD4 hdN
  have hmp : N/(10^9*(Q*D^9)) ≤ N :=
    (Nat.le_mul_of_pos_left _ hK).trans hmu
  have hbasePos : 0<Q*D^9 := Nat.mul_pos hQ hD9
  refine ⟨hm,hm₀,by omega,by omega,by omega,by omega,hdN,?_,?_,h₀⟩
  · convert hmu using 1; ring
  · convert hml using 1; ring

theorem small_indices {m : ℕ} (i j r s : Fin m) (n : ℕ) (hn : n≤2) :
    ((n:ℤ)*((i:ℤ)-(j:ℤ))-((r:ℤ)-(s:ℤ))).natAbs ≤ 3*m := by
  have h₁ := i.isLt
  have h₂ := j.isLt
  have h₃ := r.isLt
  have h₄ := s.isLt
  have hval (z : ℤ) (hl : -(3*(m:ℤ))≤z) (hu : z≤3*(m:ℤ)) : z.natAbs≤3*m := by
    cases z <;> simp only [Int.ofNat_eq_natCast,Int.natAbs_natCast,
      Int.negSucc_eq] at * <;> omega
  apply hval <;> rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with h|h|h <;> subst n <;> push_cast <;> omega

theorem bad_fraction {N D Q p m m₀ : ℕ} [NeZero p] (sc : ScaleFacts N D Q p m m₀)
    (hN : 2*N≤p) (hD : 0<D) :
    ((badCenters (p := p) N (2*Q*m)).card:ℝ) ≤ 6/10^9*p := by
  have hc := card_bad (p := p) N (2*Q*m)
  have hd : 0<D^9 := by positivity
  have h₁ : 10^9*(Q*m) ≤ (10^9*D^9)*(Q*m) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right (10^9) hd)
  have h₂ : 10^9*(Q*m) ≤ N := h₁.trans sc.step_budget
  have hc' : ((badCenters (p:=p) N (2*Q*m)).card:ℝ) ≤ 4*(2*(Q:ℝ)*m) := by exact_mod_cast hc
  have hN' : 2*(N:ℝ) ≤ p := by exact_mod_cast hN
  have h₂' : (10:ℝ)^9*((Q:ℝ)*m) ≤ N := by exact_mod_cast h₂
  linarith

end Erdos142Window
