import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! A two-dimensional torus digit region for three-term progressions.
The last triangular strip is supported above t=3P/4. -/
namespace LTS142.ThreeLayer

def Low (P t z : ℤ) : Prop :=
  0≤t ∧ 6144*t≤3070*P ∧ |z|<P ∧ 3*|z|<P+6*t

def High (P t z : ℤ) : Prop :=
  P≤2*t ∧ 2*|z|<P ∧ 3*|z|<5*P-6*t ∧
    (4*t<3*P ∨ 12*|z|<19*P-24*t)

def Cell (P t z k : ℤ) : Prop :=
  (Low P t z ∧ 4∣k) ∨ (High P t z ∧ Odd k)

theorem cell_bounds {P t z k : ℤ} (hP : 0<P) (h : Cell P t z k) :
    0≤t ∧ t<P ∧ |z|<P := by
  rcases h with ⟨⟨h₁,h₂,h₃,h₄⟩,_⟩ | ⟨⟨h₁,h₂,h₃,h₄⟩,_⟩ <;> have := abs_nonneg z <;> omega

theorem multiple_bound {P C j v : ℤ} (hP : 0<P) (hv : v=P*j)
    (h : -C*P<v ∧ v<C*P) : -C<j ∧ j<C := by
  constructor
  · apply (mul_lt_mul_iff_right₀ hP).mp
    simpa only [mul_comm P] using (hv ▸ h.1 : -C*P<P*j)
  · apply (mul_lt_mul_iff_right₀ hP).mp
    simpa only [mul_comm P] using (hv ▸ h.2 : P*j<C*P)

theorem transverse_bound {x y z : ℤ} :
    -( |x|+2*|y|+|z|)≤x-2*y+z ∧ x-2*y+z≤|x|+2*|y|+|z| := by
  have := le_abs_self x
  have := neg_abs_le x
  have := le_abs_self y
  have := neg_abs_le y
  have := le_abs_self z
  have := neg_abs_le z
  omega

/-- A low-low pair cannot wrap to an upper-layer midpoint. -/
theorem no_low_low {P t u v x y z a b c j : ℤ} (hP : 0<P)
    (hx : Low P t x) (hy : High P u y) (hz : Low P v z)
    (ha : 4∣a) (hb : Odd b) (hc : 4∣c)
    (he : t-2*u+v= -P) (hf : x-2*y+z=P*(4*j-a+2*b-c)) : False := by
  have hbds := transverse_bound (x:=x) (y:=y) (z:=z)
  unfold Low at hx hz; unfold High at hy
  have hsmall := multiple_bound (C:=2) hP hf (by constructor <;> omega)
  obtain ⟨a',ha'⟩ := ha; obtain ⟨b',hb'⟩ := hb; obtain ⟨c',hc'⟩ := hc
  omega

/-- Above the old height 3P/4, a mixed pair is excluded by the narrower
triangular upper strip. -/
theorem no_mixed {P t u v x y z a b c j : ℤ} (hP : 0<P)
    (hx : Low P t x) (hy : High P u y) (hz : High P v z)
    (ha : 4∣a) (hb : Odd b) (hc : Odd c)
    (he : t-2*u+v= -P) (hf : x-2*y+z=P*(4*j-a+2*b-c)) : False := by
  have hbds := transverse_bound (x:=x) (y:=y) (z:=z)
  unfold Low at hx; unfold High at hy hz
  have hsmall := multiple_bound (C:=1) hP hf (by constructor <;> omega)
  obtain ⟨a',ha'⟩ := ha; obtain ⟨b',hb'⟩ := hb; obtain ⟨c',hc'⟩ := hc
  omega

/-- Every modular triple has a nonnegative carry in its first coordinate. -/
theorem forward_carry {P t u v x y z a b c j i : ℤ} (hP : 0<P)
    (hx : Cell P t x a) (hy : Cell P u y b) (hz : Cell P v z c)
    (he : t-2*u+v=P*i) (hf : x-2*y+z=P*(4*j-a+2*b-c)) : i=0 ∨ i=1 := by
  have ht := cell_bounds hP hx
  have hu := cell_bounds hP hy
  have hv := cell_bounds hP hz
  have hidx := multiple_bound (C:=2) hP he (by constructor <;> omega)
  by_contra! hbad
  have hn : i= -1 := by omega
  rw [hn,mul_neg_one] at he
  rcases hy with ⟨hy,hb⟩|⟨hy,hb⟩
  · unfold Low at hy; omega
  rcases hx with ⟨hx,ha⟩|⟨hx,ha⟩ <;> rcases hz with ⟨hz,hc⟩|⟨hz,hc⟩
  · exact no_low_low hP hx hy hz ha hb hc he hf
  · exact no_mixed hP hx hy hz ha hb hc he hf
  · apply no_mixed hP hz hy hx hc hb ha (j:=j) (by omega)
    nlinarith only [hf]
  · unfold High at hx hz; omega

/-- When the first-coordinate carry vanishes, either the transverse
coordinate lifts or the first coordinates are separated by the strip. -/
theorem ordinary_or_gap {P t u v x y z a b c j : ℤ} (hP : 0<P)
    (hx : Cell P t x a) (hy : Cell P u y b) (hz : Cell P v z c)
    (he : t-2*u+v=0) (hf : x-2*y+z=P*(4*j-a+2*b-c)) :
    x-2*y+z=0 ∨ P≤3072*(t-v) ∨ P≤3072*(v-t) := by
  have hbds := transverse_bound (x:=x) (y:=y) (z:=z)
  rcases hx with ⟨hx,⟨a',ha'⟩⟩|⟨hx,⟨a',ha'⟩⟩ <;>
    rcases hz with ⟨hz,⟨c',hc'⟩⟩|⟨hz,⟨c',hc'⟩⟩
  · rcases hy with ⟨hy,⟨b',hb'⟩⟩ | ⟨hy,_⟩
    · unfold Low at hx hy hz
      have hsmall := multiple_bound (C:=4) hP hf (by constructor <;> omega)
      have hzero : 4*j-a+2*b-c=0 := by omega
      simp [hzero] at hf; exact Or.inl hf
    · unfold Low at hx hz; unfold High at hy; omega
  · unfold Low at hx; unfold High at hz; omega
  · unfold Low at hz; unfold High at hx; omega
  · rcases hy with ⟨hy,_⟩|⟨hy,⟨b',hb'⟩⟩
    · unfold High at hx hz; unfold Low at hy; omega
    · unfold High at hx hy hz
      have hsmall := multiple_bound (C:=2) hP hf (by constructor <;> omega)
      have hzero : 4*j-a+2*b-c=0 := by omega
      simp [hzero] at hf; exact Or.inl hf

end LTS142.ThreeLayer
