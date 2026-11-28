import ThreeLayerGeometry

namespace LTS142.ThreeLayer

def energy (t z : ℤ) : ℤ := 943718400*t^2+z^2

theorem squared_bounds {P t z k : ℤ} (hP : 0<P) (h : Cell P t z k) :
    t^2≤P^2 ∧ z^2≤P^2 := by
  obtain ⟨ht,ht',hz⟩ := cell_bounds hP h
  have hz' := abs_lt.mp hz
  constructor
  · exact pow_le_pow_left₀ ht ht'.le _
  · rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg _) hz.le _

theorem energy_bounds {P t z k : ℤ} (hP : 0<P) (h : Cell P t z k) :
    0≤energy t z ∧ energy t z≤943718401*P^2 := by
  obtain ⟨ht,hz⟩ := squared_bounds hP h
  unfold energy; constructor
  · positivity
  · nlinarith only [ht,hz]

/-- The endpoint movement in both torus coordinates is controlled by the
second difference of a single integer weight. -/
theorem triple_energy {P t u v x y z a b c j i : ℤ} (hP : 0<P)
    (hx : Cell P t x a) (hy : Cell P u y b) (hz : Cell P v z c)
    (he : t-2*u+v=P*i) (hf : x-2*y+z=P*(4*j-a+2*b-c)) :
    (t-v)^2+(x-z)^2≤4*(energy t x+energy v z-2*energy u y) := by
  obtain ⟨_,hx₂⟩ := squared_bounds hP hx
  obtain ⟨_,hy₂⟩ := squared_bounds hP hy
  obtain ⟨_,hz₂⟩ := squared_bounds hP hz
  have big (hcost : 8*P^2≤943718400*(t^2+v^2-2*u^2))
      (hbase : (t-v)^2≤2*(t^2+v^2-2*u^2)) :
      (t-v)^2+(x-z)^2≤4*(energy t x+energy v z-2*energy u y) := by
    unfold energy
    nlinarith only [hcost,hbase,hx₂,hy₂,hz₂,sq_nonneg (x+z),sq_nonneg x,sq_nonneg z,
      sq_nonneg (t-v)]
  rcases forward_carry hP hx hy hz he hf with rfl|rfl
  · rw [mul_zero] at he
    have hid : 2*(t^2+v^2-2*u^2)=(t-v)^2 := by
      nlinarith only [congrArg (·^2) (show t+v=2*u by omega)]
    rcases ordinary_or_gap hP hx hy hz he hf with hzero|hpos|hneg
    · have ht : 2*(x^2+z^2-2*y^2)=(x-z)^2 := by
        nlinarith only [congrArg (·^2) (show x+z=2*y by omega)]
      unfold energy
      nlinarith only [hid,ht,sq_nonneg (t-v),sq_nonneg (x-z)]
    · have hsq := pow_le_pow_left₀ hP.le hpos 2
      exact big (by nlinarith only [hsq,hid,sq_nonneg (t-v)]) hid.ge
    · have hsq := pow_le_pow_left₀ hP.le hneg 2
      exact big (by nlinarith only [hsq,hid,sq_nonneg (t-v)]) hid.ge
  · rw [mul_one] at he
    have hu := (cell_bounds hP hy).1
    have hcur : (t-v)^2+P^2 ≤ 2*(t^2+v^2-2*u^2) := by
      nlinarith only [congrArg (·^2) (show t+v=2*u+P by omega),mul_nonneg hu hP.le]
    exact big (by nlinarith only [hcur,sq_nonneg (t-v),sq_nonneg P])
      (by nlinarith only [hcur,sq_nonneg P])

end LTS142.ThreeLayer
