import RealDerivative

namespace LTS142.RealPhases
open Finset Erdos142Fourier LTS142.Quadratic
variable {p : ℕ} [NeZero p] [Fact p.Prime] (χ : Character p)

theorem point_mass (hp : 2<p) (f : ZMod p → ℂ) (h v : ZMod p) :
    (p:ℝ)*‖derivative χ f h v‖^2≤
      8*∑ k, (‖rd χ f k h v false‖^2+‖rd χ f k h v true‖^2) := by
  let A (k : ZMod p) := ‖rd χ f k h v false‖
  let B (k : ZMod p) := ‖rd χ f k h v true‖
  let S (k : ZMod p) := A k+B k
  have pp : 0<(p:ℝ) := by exact_mod_cast NeZero.pos p
  have first : (p:ℝ)*‖derivative χ f h v‖≤2*∑ k, S k := by
    by_cases hz : h=0
    · subst h
      have hpoint (k : ZMod p) : ‖derivative χ f 0 v‖≤S k := by
        rw [←recover_zero χ f k v]; exact norm_add_le _ _
      have total := sum_le_sum (s:=univ) (fun k _ => hpoint k)
      simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at total
      have pos : 0≤∑ k, S k := total.trans' (by positivity)
      linarith only [total,pos]
    · have two : (2:ZMod p)≠0 := by intro e; have z:=LTS142.DigitBox.small_cast_inj hp (show 0<p by omega) (show ((2:ℕ):ZMod p)=(0:ℕ) by simpa using e); omega
      have e := congrArg norm (recover_nonzero χ f h v (mul_ne_zero two hz))
      rw [norm_mul,Complex.norm_natCast] at e
      apply (e.le.trans (norm_sum_le _ _)).trans
      rw [mul_sum]; apply sum_le_sum; intro k _
      simp only [norm_mul,χ.norm_one,mul_one,Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
  have cauchy := sum_sq_le_sum_mul_sum_of_sq_le_mul (R:=ℝ) (univ:Finset (ZMod p))
    (r:=S) (f:=fun _ => 1) (g:=fun k => S k^2) (fun _ _ => by norm_num)
    (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] at cauchy
  have pair (k : ZMod p) : S k^2≤2*(A k^2+B k^2) := by
    dsimp only [S]; nlinarith only [sq_nonneg (A k-B k)]
  have total := sum_le_sum (s:=univ) (fun k _ => pair k)
  rw [←mul_sum] at total
  have cap := cauchy.trans (mul_le_mul_of_nonneg_left total pp.le)
  change (p:ℝ)*‖derivative χ f h v‖^2≤8*∑ k, (A k^2+B k^2)
  apply le_of_mul_le_mul_left (a:=(p:ℝ)) _ pp
  nlinarith only [pow_le_pow_left₀ (by positivity) first 2,cap]

theorem choose_real (hp : 2<p) (f : ZMod p → ℂ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) :
    ∃ (k : ZMod p) (t : Bool),
     (∑ h∈H, ‖derivative χ f h (ξ h)‖^2)≤16*∑ h∈H, ‖rd χ f k h (ξ h) t‖^2 := by
  classical
  let E (i : ZMod p × Bool) := ∑ h∈H, ‖rd χ f i.1 h (ξ h) i.2‖^2
  obtain ⟨i,_,top⟩ := (univ:Finset (ZMod p × Bool)).exists_max_image E univ_nonempty
  refine ⟨i.1,i.2,?_⟩
  have total := sum_le_sum (s:=H) (fun h _ => point_mass χ hp f h (ξ h))
  rw [←mul_sum,←mul_sum,sum_comm] at total
  simp only [sum_add_distrib] at total
  have cap := sum_le_sum (s:=(univ:Finset (ZMod p))) (fun k _ =>
    add_le_add (top (k,false) (mem_univ _)) (top (k,true) (mem_univ _)))
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at cap
  change (∑ k, (E (k,false)+E (k,true)))≤(p:ℝ)*(E i+E i) at cap
  change (p:ℝ)*_≤8*((∑ k, E (k,false))+(∑ k, E (k,true))) at total
  rw [sum_add_distrib] at cap
  change _≤16*E i
  apply le_of_mul_le_mul_left (a:=(p:ℝ)) _ (by exact_mod_cast NeZero.pos p)
  nlinarith only [total,cap]

end LTS142.RealPhases
