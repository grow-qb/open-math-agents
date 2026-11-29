import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Finite Fourier algebra for a normalized transform on a cyclic group.
The energy expansion follows the proof of FejerGrid.energy supplied by
ChristFollower873461 in team note #190655. -/
namespace Erdos142Fourier
open Finset
open scoped ComplexConjugate

/-- The finite identities used below, bundled so that the algebraic proofs
are independent of the analytic presentation of the standard character. -/
structure Character (p : ℕ) [NeZero p] where
  val : ZMod p → ℂ
  zero : val 0 = 1
  add : ∀ a b, val (a+b) = val a * val b
  conj_neg : ∀ a, conj (val a) = val (-a)
  norm_one : ∀ a, ‖val a‖ = 1
  orth : ∀ a, (∑ x : ZMod p, val (a*x)) = if a=0 then (p:ℂ) else 0

variable {p : ℕ} [NeZero p] (χ : Character p)

noncomputable def wave (c : ZMod p → ℂ) (x : ZMod p) : ℂ :=
  ∑ j, c j * χ.val (j*x)

noncomputable def hat (f : ZMod p → ℂ) (j : ZMod p) : ℂ :=
  (p:ℂ)⁻¹ * ∑ x, f x * χ.val (-(j*x))

theorem inversion (f : ZMod p → ℂ) (x : ZMod p) : wave χ (hat χ f) x = f x := by
  classical
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have inner (t : ZMod p) :
      (∑ j : ZMod p, (f t * χ.val (-(j*t))) * χ.val (j*x)) =
        f t * (if (x-t)=0 then (p:ℂ) else 0) := by
    rw [← χ.orth, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [show (x-t)*j = -(j*t)+j*x by ring, χ.add, mul_assoc]
  calc
    _ = (p:ℂ)⁻¹ * ∑ j, ∑ t, (f t * χ.val (-(j*t))) * χ.val (j*x) := by
      unfold wave hat
      simp only [mul_sum, sum_mul, mul_assoc]
    _ = _ := by rw [sum_comm]; simp_rw [inner]; simp [sub_eq_zero]; field_simp

theorem energy (c : ZMod p → ℂ) :
    (∑ x, ‖wave χ c x‖^2) = p * ∑ j, ‖c j‖^2 := by
  classical
  have inner (j l : ZMod p) :
      (∑ x, (c j * χ.val (j*x)) * conj (c l * χ.val (l*x))) =
      if j=l then (p:ℂ) * (‖c j‖^2 : ℝ) else 0 := by
    calc
      _ = c j * conj (c l) * ∑ x, χ.val ((j-l)*x) := by
        rw [mul_sum]; apply sum_congr rfl; intro x _
        rw [map_mul (starRingEnd ℂ), χ.conj_neg, sub_mul, sub_eq_add_neg, χ.add]
        ring
      _ = _ := by rw [χ.orth]; by_cases h : j=l <;> simp [h, sub_eq_zero, Complex.mul_conj, Complex.sq_norm, mul_comm]
  have total : (∑ x, ((‖wave χ c x‖^2 : ℝ) : ℂ)) =
      (p:ℂ) * (∑ j, ((‖c j‖^2 : ℝ) : ℂ)) := by
    calc
      _ = ∑ x, wave χ c x * conj (wave χ c x) := by simp only [Complex.mul_conj, Complex.sq_norm]
      _ = ∑ j, ∑ l, ∑ x, (c j * χ.val (j*x)) * conj (c l * χ.val (l*x)) := by
        unfold wave
        simp only [map_sum, sum_mul]
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ = _ := by simp_rw [inner]; simp [mul_sum]
  exact_mod_cast total

theorem parseval (f : ZMod p → ℂ) :
    (∑ x, ‖f x‖^2) = p * ∑ j, ‖hat χ f j‖^2 := by
  simpa only [inversion] using energy χ (hat χ f)

theorem wave_sub (a b : ZMod p → ℂ) (x : ZMod p) :
    wave χ (fun j => a j-b j) x = wave χ a x - wave χ b x := by
  simp [wave, sub_mul, sum_sub_distrib]

theorem wave_bound (c : ZMod p → ℂ) (x : ZMod p) :
    ‖wave χ c x‖ ≤ ∑ j, ‖c j‖ := by
  unfold wave
  exact (norm_sum_le _ _).trans_eq (by simp [Complex.norm_mul, χ.norm_one])

end Erdos142Fourier

/-! The specific character e(x/p), with a quantitative bound at the generator.
The character instance below constructs every finite identity required by the
Fourier algebra from the specified complex exponential. -/
namespace Erdos142Fourier
open Finset
open scoped ComplexConjugate Real
variable {p : ℕ} [NeZero p]

noncomputable def eNat (p n : ℕ) : ℂ := Complex.exp (2*Real.pi*Complex.I*n/p)

theorem eNat_add (p n m : ℕ) : eNat p (n+m) = eNat p n*eNat p m := by
  unfold eNat
  rw [← Complex.exp_add, Nat.cast_add]; congr 1; ring

theorem eNat_mod (p n : ℕ) [NeZero p] : eNat p (n%p) = eNat p n := by
  have hp : p ≠ 0 := NeZero.ne p
  have he : eNat p (p*(n/p)) = 1 :=
    (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hp).mpr (dvd_mul_right _ _)
  calc
    _ = eNat p (n%p)*eNat p (p*(n/p)) := by rw [he,mul_one]
    _ = eNat p n := by rw [← eNat_add, Nat.mod_add_div]

noncomputable def canonical (x : ZMod p) := eNat p x.val

omit [NeZero p] in
theorem canonical_zero : canonical (0 : ZMod p) = 1 := by simp [canonical, eNat]
theorem canonical_add (x y : ZMod p) : canonical (x+y) = canonical x*canonical y := by
  simp only [canonical, ZMod.val_add, eNat_mod, eNat_add]

omit [NeZero p] in
theorem canonical_norm (x : ZMod p) : ‖canonical x‖=1 := by
  have h : (2*Real.pi*Complex.I*(x.val:ℂ)/p) =
      ((2*Real.pi*(x.val:ℝ)/(p:ℝ):ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [canonical,eNat,h,Complex.norm_exp_ofReal_mul_I]

theorem canonical_conj (x : ZMod p) : conj (canonical x) = canonical (-x) := by
  apply mul_left_cancel₀ (a := canonical x) (by simp [canonical,eNat,Complex.exp_ne_zero])
  rw [Complex.mul_conj, ← Complex.sq_norm, canonical_norm, ← canonical_add]
  simp [canonical_zero]

theorem canonical_orth (a : ZMod p) :
    (∑ x : ZMod p, canonical (a*x)) = if a=0 then (p:ℂ) else 0 := by
  classical
  by_cases ha : a=0
  · simp [ha,canonical_zero]
  rw [if_neg ha]
  have hne : canonical a ≠ 1 := by
    intro he
    have hd := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (NeZero.ne p)).mp he
    have hval : 0 < a.val := Nat.pos_of_ne_zero fun h => ha ((ZMod.val_eq_zero a).mp h)
    have := Nat.le_of_dvd hval hd
    exact (Nat.not_le_of_gt (ZMod.val_lt a)) this
  set S := ∑ x : ZMod p, canonical (a*x)
  have hh : S = S * canonical a := by
    calc
      _ = ∑ x : ZMod p, canonical (a*(x+1)) :=
        by
        have hs := Equiv.sum_comp (Equiv.addRight (1:ZMod p)) (fun x : ZMod p => canonical (a*x))
        exact hs.symm
      _ = S * canonical a := by simp [S,mul_add,canonical_add,sum_mul]
  have hzero : S*(canonical a-1)=0 := by rw [mul_sub,mul_one,← hh,sub_self]
  exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hne)

noncomputable def standardCharacter (p : ℕ) [NeZero p] : Character p where
  val := canonical
  zero := canonical_zero
  add := canonical_add
  conj_neg := canonical_conj
  norm_one := canonical_norm
  orth := canonical_orth

theorem generator_bound (hp : 8 ≤ p) :
    ‖(standardCharacter p).val 1-1‖ ≤ 16/(p:ℝ) := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have : Fact (1<p) := ⟨by omega⟩
  have hπ := Real.pi_le_four
  have hz : ‖(2*Real.pi*Complex.I/(p:ℂ))‖ ≤ 8/(p:ℝ) := by
    simp only [Complex.norm_div, Complex.norm_mul, Complex.norm_natCast,
      Complex.norm_I, Complex.norm_of_nonneg Real.pi_pos.le, mul_one]
    norm_num
    gcongr
    linarith
  have hp8 : (8:ℝ) ≤ p := by exact_mod_cast hp
  have hu : 8/(p:ℝ)≤1 := (div_le_iff₀ hp0).mpr (by linarith)
  have he := Complex.norm_exp_sub_one_le (hz.trans hu)
  change ‖eNat p (1:ZMod p).val - 1‖ ≤ _
  rw [ZMod.val_one, eNat, Nat.cast_one, mul_one]
  calc
    _ ≤ 2 * ‖2*Real.pi*Complex.I/(p:ℂ)‖ := he
    _ ≤ 2 * (8/(p:ℝ)) := by gcongr
    _ = _ := by ring

end Erdos142Fourier

namespace LTS142.FrequencyGraph
open Finset Erdos142Fourier
open scoped ComplexConjugate
variable {p : ℕ} [NeZero p] (χ : Character p)
abbrev P (p : ℕ) := ZMod p × ZMod p
def dom (u : P p) := u.1+u.2
def cod (ξ : ZMod p → ZMod p) (u : P p) := ξ u.1+ξ u.2
noncomputable def graphSum (ξ : ZMod p → ZMod p) (t z : ZMod p) := ∑ h, χ.val (z*h-t*ξ h)
def graphCount (ξ : ZMod p → ZMod p) :=
  (univ.filter (fun q : P p × P p => dom q.1=dom q.2 ∧ cod ξ q.1=cod ξ q.2)).card

theorem fourth_expand (ξ : ZMod p → ZMod p) (t z : ZMod p) :
    ((‖graphSum χ ξ t z‖^4:ℝ):ℂ)=∑ u : P p, ∑ v : P p,
      χ.val ((dom u-dom v)*z-(cod ξ u-cod ξ v)*t) := by
  let g := graphSum χ ξ t z
  have sq : g^2=∑ u : P p, χ.val (dom u*z-cod ξ u*t) := by
    rw [Fintype.sum_prod_type,pow_two]; dsimp [g,graphSum]; rw [sum_mul]
    apply sum_congr rfl; intro x hx; rw [mul_sum]; apply sum_congr rfl; intro y hy
    rw [←χ.add]; dsimp [dom,cod]; congr 1; ring
  have pow : ((‖g‖^4:ℝ):ℂ)=g^2*conj (g^2) := by
    rw [Complex.mul_conj,←Complex.sq_norm,norm_pow]; push_cast; ring
  change ((‖g‖^4:ℝ):ℂ)=_
  rw [pow,sq,map_sum,sum_mul]
  apply sum_congr rfl; intro u hu; rw [mul_sum]; apply sum_congr rfl; intro v hv
  rw [χ.conj_neg,←χ.add]; congr 1; ring

theorem graph_orth (a b : ZMod p) :
    (∑ t : ZMod p, ∑ z : ZMod p, χ.val (a*z-b*t))=if a=0 ∧ b=0 then (p:ℂ)^2 else 0 := by
  simp_rw [sub_eq_add_neg,←neg_mul,χ.add,←sum_mul,χ.orth,←mul_sum,χ.orth]
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [ha,hb,pow_two]

theorem graph_moment (ξ : ZMod p → ZMod p) :
    (∑ t : ZMod p,∑ z : ZMod p, ‖graphSum χ ξ t z‖^4)=(p:ℝ)^2*graphCount ξ := by
  classical
  have val : (∑ t : ZMod p, ∑ z : ZMod p, ((‖graphSum χ ξ t z‖^4:ℝ):ℂ))=(p:ℂ)^2*graphCount ξ := by
    let K (w : P p) (v : P p × P p) := χ.val ((dom v.1-dom v.2)*w.2-(cod ξ v.1-cod ξ v.2)*w.1)
    calc
      _ = ∑ w : P p, ((‖graphSum χ ξ w.1 w.2‖^4:ℝ):ℂ) := (Fintype.sum_prod_type _).symm
      _ = ∑ w : P p, ∑ v : P p × P p, K w v := by
        apply sum_congr rfl; intro w _
        rw [Fintype.sum_prod_type]; exact fourth_expand χ ξ _ _
      _ = ∑ v : P p × P p, ∑ w : P p, K w v := sum_comm
      _ = ∑ v : P p × P p, if dom v.1=dom v.2 ∧ cod ξ v.1=cod ξ v.2 then (p:ℂ)^2 else 0 := by
        apply sum_congr rfl; intro v _
        rw [Fintype.sum_prod_type]; dsimp [K]; rw [graph_orth]; simp [sub_eq_zero]
      _ = _ := by simp [graphCount,←sum_filter,mul_comm]
  exact_mod_cast val
end LTS142.FrequencyGraph

namespace LTS142.FrequencyGraph
open Finset Erdos142Fourier
variable {p : ℕ} [NeZero p] (χ : Character p)

theorem fourth_sum (v : ZMod p → ℝ) : (∑ t, v t)^4≤(p:ℝ)^3*∑ t, (v t)^4 := by
  have first := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod p)) (fun _ => (1:ℝ)) v
  have next := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod p)) (fun _ => (1:ℝ)) (fun t => (v t)^2)
  simp only [one_mul,one_pow,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] at first next
  have sq := pow_le_pow_left₀ (sq_nonneg _) first 2
  have sc := mul_le_mul_of_nonneg_left next (sq_nonneg (p:ℝ))
  simp_rw [←pow_mul] at sc; norm_num at sc
  nlinarith only [sq,sc]

theorem conclude_energy (ξ sel : ZMod p → ZMod p) {η : ℝ} (pos : 0≤η)
    (le : (p:ℝ)^2*η≤∑ t, ‖graphSum χ ξ t (sel t)‖) :
    (p:ℝ)^3*η^4≤graphCount ξ := by
  let v := fun t => ‖graphSum χ ξ t (sel t)‖
  have all := sum_le_sum (s:=univ) (fun t _ => single_le_sum (s:=univ)
    (f:=fun z => ‖graphSum χ ξ t z‖^4) (fun z _ => by positivity) (mem_univ (sel t)))
  rw [graph_moment] at all
  have ppos : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  have e := (pow_le_pow_left₀ (by positivity) le 4).trans (fourth_sum v)
  have L := e.trans (mul_le_mul_of_nonneg_left all (by positivity))
  apply le_of_mul_le_mul_left (a:=(p:ℝ)^5) _ (by positivity)
  nlinarith only [L]
end LTS142.FrequencyGraph

namespace LTS142.FrequencyGraph
open Finset Erdos142Fourier
open scoped ComplexConjugate
variable {p : ℕ} [NeZero p] (χ : Character p)

noncomputable def raw (f : ZMod p → ℝ) (h v : ZMod p) := ∑ x : ZMod p, ((f x*f (x+h):ℝ):ℂ)*χ.val (x*v)
noncomputable def slice (f : ZMod p → ℝ) (t x : ZMod p) : ℂ := (f x*f (x+t):ℝ)

theorem square_shift (f : ZMod p → ℝ) (h v : ZMod p) :
    ((‖raw χ f h v‖^2:ℝ):ℂ)=∑ t : ZMod p, (∑ x : ZMod p, conj (slice f t x)*slice f t (x+h))*χ.val (-(t*v)) := by
  let g (x : ZMod p) := ((f x*f (x+h):ℝ):ℂ)*χ.val (x*v)
  have eq (x : ZMod p) : (∑ y : ZMod p, g x*conj (g y))=
      ∑ t : ZMod p, (conj (slice f t x)*slice f t (x+h))*χ.val (-(t*v)) := by
    rw [←Equiv.sum_comp (Equiv.addLeft x) (fun y => g x*conj (g y))]
    apply sum_congr rfl; intro t ht; dsimp [g,slice]
    simp only [map_mul,Complex.conj_ofReal,χ.conj_neg,Complex.ofReal_mul]
    have z := congrArg χ.val (show x*v+ -((x+t)*v)= -(t*v) by ring)
    rw [χ.add] at z; rw [←z,show x+h+t=x+t+h by ring]; ring
  change ((‖∑ x, g x‖^2:ℝ):ℂ)=_
  rw [Complex.sq_norm,←Complex.mul_conj,map_sum,sum_mul]
  simp_rw [mul_sum,eq]; rw [sum_comm]; simp [sum_mul]

theorem autocorrelation (g : ZMod p → ℂ) (h : ZMod p) :
    (∑ x : ZMod p, conj (g x)*g (x+h))=(p:ℂ)*∑ z : ZMod p, ((‖hat χ g z‖^2:ℝ):ℂ)*χ.val (z*h) := by
  let c := hat χ g
  have eq (z : ZMod p) : (∑ x : ZMod p, conj (g x)*χ.val (z*x))=(p:ℂ)*conj (c z) := by
    have hp : (p:ℂ)≠0 := by exact_mod_cast NeZero.ne p
    dsimp only [c,hat]; simp only [map_mul,map_inv₀,map_natCast,map_sum,χ.conj_neg,neg_neg]
    rw [←mul_assoc,mul_inv_cancel₀ hp,one_mul]
  have expand (x : ZMod p) : g (x+h)=∑ z, c z*χ.val (z*x)*χ.val (z*h) := by
    rw [←inversion χ g (x+h)]; simp [wave,c,mul_add,χ.add,mul_assoc]
  simp_rw [expand,mul_sum]; rw [sum_comm]; apply sum_congr rfl
  intro z _
  have shape (x : ZMod p) : conj (g x)*(c z*χ.val (z*x)*χ.val (z*h))=
      (c z*χ.val (z*h))*(conj (g x)*χ.val (z*x)) := by ring
  simp_rw [shape,←mul_sum,eq]
  change _=(p:ℂ)*(((‖c z‖^2:ℝ):ℂ)*χ.val (z*h))
  rw [Complex.sq_norm,←Complex.mul_conj]; ring

theorem spectrum_identity (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) :
    ((∑ h : ZMod p, ‖raw χ f h (ξ h)‖^2:ℝ):ℂ)=
      (p:ℂ)*∑ t : ZMod p, ∑ z : ZMod p, ((‖hat χ (slice f t) z‖^2:ℝ):ℂ)*graphSum χ ξ t z := by
  rw [Complex.ofReal_sum]; simp_rw [square_shift]; simp_rw [autocorrelation χ]; rw [sum_comm,mul_sum]; apply sum_congr rfl
  intro t _; simp_rw [mul_sum,sum_mul]; rw [sum_comm]; apply sum_congr rfl
  intro z _
  unfold graphSum; simp_rw [mul_sum]
  apply sum_congr rfl; intro h _
  rw [sub_eq_add_neg,χ.add]; ring
end LTS142.FrequencyGraph

namespace LTS142.FrequencyGraph
open Finset Erdos142Fourier
variable {p : ℕ} [NeZero p] (χ : Character p)

theorem slice_mass (f : ZMod p → ℝ) (bounded : ∀ x, |f x|≤1) (t : ZMod p) :
    (∑ z, ‖hat χ (slice f t) z‖^2)≤1 := by
  have sq (x : ZMod p) : ‖slice f t x‖^2≤1 := by
    have le := mul_le_mul (bounded x) (bounded (x+t)) (abs_nonneg _) (by norm_num)
    have norm : ‖slice f t x‖≤1 := by simpa [slice,Complex.norm_real,Real.norm_eq_abs,abs_mul] using le
    simpa using pow_le_pow_left₀ (norm_nonneg _) norm 2
  have all:=sum_le_sum (s:=univ) (fun x _ => sq x)
  rw [parseval χ] at all; simp [ZMod.card] at all
  have pp : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  apply le_of_mul_le_mul_left (a:=(p:ℝ)) _ pp; simpa using all

theorem selected_mass (f : ZMod p → ℝ) (bounded : ∀ x, |f x|≤1) (ξ : ZMod p → ZMod p) :
    ∃ sel : ZMod p → ZMod p, (∑ h, ‖raw χ f h (ξ h)‖^2)≤(p:ℝ)*∑ t, ‖graphSum χ ξ t (sel t)‖ := by
  classical
  have peak (t : ZMod p) := univ.exists_max_image (fun z => ‖graphSum χ ξ t z‖) univ_nonempty
  let sel := fun t => (peak t).choose
  have cap (t z : ZMod p) : ‖graphSum χ ξ t z‖≤‖graphSum χ ξ t (sel t)‖ :=
    (peak t).choose_spec.2 z (mem_univ _)
  let b := fun t z => ‖hat χ (slice f t) z‖^2
  have row (t : ZMod p) : ‖∑ z, ((b t z:ℝ):ℂ)*graphSum χ ξ t z‖≤‖graphSum χ ξ t (sel t)‖ := by
    have small (z : ZMod p) : ‖((b t z:ℝ):ℂ)*graphSum χ ξ t z‖≤b t z*‖graphSum χ ξ t (sel t)‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (cap t z) (sq_nonneg _)
    have r := (norm_sum_le _ _).trans (sum_le_sum (s:=univ) (fun z _ => small z))
    rw [←sum_mul] at r
    exact r.trans ((mul_le_mul_of_nonneg_right (slice_mass χ f bounded t) (norm_nonneg _)).trans_eq (one_mul _))
  have inner := (norm_sum_le _ _).trans (sum_le_sum (s:=univ) (fun t _ => row t))
  have eq := congrArg norm (spectrum_identity χ f ξ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)),norm_mul,Complex.norm_natCast] at eq
  exact ⟨sel,eq.le.trans (mul_le_mul_of_nonneg_left inner (Nat.cast_nonneg _))⟩
end LTS142.FrequencyGraph

namespace LTS142.FrequencyGraph
open Finset Erdos142Fourier
variable {p : ℕ} [NeZero p]

theorem derivative_graph_energy (χ : Character p) (f : ZMod p → ℝ) (η : ℝ) (ξ : ZMod p → ZMod p)
    (bounded : ∀ x, |f x|≤1) (nonnegative : 0≤η) (mass : (p:ℝ)^3*η≤∑ h, ‖raw χ f h (ξ h)‖^2) :
    (p:ℝ)^3*η^4≤graphCount ξ := by
  obtain ⟨sel,selected⟩ := selected_mass χ f bounded ξ
  apply conclude_energy χ ξ sel nonnegative
  have pp : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  apply le_of_mul_le_mul_left (a:=(p:ℝ)) _ pp
  nlinarith only [mass,selected]

def sourceCount (ξ : ZMod p → ZMod p) :=
  ((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
    (fun q => q.1+q.2.1=q.2.2.1+q.2.2.2 ∧ ξ q.1+ξ q.2.1=ξ q.2.2.1+ξ q.2.2.2)).card

theorem same_ordered_count (ξ : ZMod p → ZMod p) : graphCount ξ=sourceCount ξ := by
  classical
  let A := univ.filter (fun q : P p × P p => dom q.1=dom q.2 ∧ cod ξ q.1=cod ξ q.2)
  let e := Equiv.prodAssoc (ZMod p) (ZMod p) (P p)
  change A.card=_
  rw [←card_image_of_injective A e.injective]; unfold sourceCount; congr 1; ext q
  constructor
  · intro h; obtain ⟨v,hv,rfl⟩:=mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
  intro h; refine mem_image.mpr ⟨e.symm q,mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply _⟩
  exact (mem_filter.mp h).2

end LTS142.FrequencyGraph

namespace LTS142.GraphChildSource
open LTS142.FrequencyGraph

def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (η : ℝ) (ξ : ZMod p → ZMod p),
    (∀ x, |f x| ≤ 1) → 0 ≤ η →
    (p : ℝ) ^ 3 * η ≤
      ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 →
    (p : ℝ) ^ 3 * η ^ 4 ≤
      (((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
          ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℝ)

theorem energy_child : H1 := by
  intro p hp f η ξ bounded pos mass
  have result := derivative_graph_energy (Erdos142Fourier.standardCharacter p) f η ξ bounded pos mass
  rw [same_ordered_count] at result; exact result
end LTS142.GraphChildSource
