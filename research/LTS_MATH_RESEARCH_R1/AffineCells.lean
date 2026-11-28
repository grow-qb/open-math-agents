import Mathlib

/-! Integer rigidity of the cells used in the sparse-frame extraction proof. -/

namespace Erdos142AffineCells

private theorem small_multiple {s x : ℤ} (hs : 0 < s) (hd : s ∣ x)
    (hlo : -s < x) (hhi : x < s) : x = 0 := by
  obtain ⟨z, rfl⟩ := hd
  rcases lt_trichotomy z 0 with hz | hz | hz
  · have h : z ≤ -1 := by omega
    have hx := mul_le_mul_of_nonneg_left h hs.le
    linarith
  · simp [hz]
  · have h : 1 ≤ z := by omega
    have hx := mul_le_mul_of_nonneg_left h hs.le
    linarith

theorem label_midpoint {Q p x y z i j l u v w : ℤ}
    (hQ : 0 < Q) (hp : 0 < p)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (hxQ : 2*x < Q) (hyQ : 2*y < Q) (hzQ : 2*z < Q)
    (hframe : Q ∣ x-2*y+z)
    (hx : x=2*p*i+u) (hy : y=2*p*j+v) (hz : z=2*p*l+w)
    (hu0 : 0 ≤ u) (hu : u < p) (hv0 : 0 ≤ v) (hv : v < p)
    (hw0 : 0 ≤ w) (hw : w < p) : i-2*j+l=0 := by
  have he : x-2*y+z=0 := small_multiple hQ hframe (by omega) (by omega)
  rw [hx,hy,hz] at he
  have hdiv : 2*p ∣ u-2*v+w := by
    refine ⟨-(i-2*j+l), ?_⟩
    linear_combination he
  have hzero : u-2*v+w=0 := small_multiple (by omega) hdiv (by omega) (by omega)
  have hprod : (2*p)*(i-2*j+l)=0 := by linear_combination he-hzero
  exact (mul_eq_zero.mp hprod).resolve_left (by omega)

theorem labels_constant {k : ℕ} (D : Set ℤ) (a : ℕ → ℤ)
    (inside : ∀ i < k, a i ∈ D)
    (free : ∀ x d : ℤ, (∀ i : ℕ, i < k → x+(i : ℤ)*d ∈ D) → d=0)
    (second : ∀ i, i+2 < k → a i-2*a (i+1)+a (i+2)=0) :
    ∀ i, i < k → a i = a 0 := by
  let d := a 1-a 0
  have diff : ∀ i : ℕ, i+1 < k → a (i+1)-a i=d := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have hprior := ih (by omega)
      have hstep := second i (by omega)
      change a (i+2)-a (i+1)=d
      linarith only [hprior,hstep]
  have line : ∀ i : ℕ, i < k → a i=a 0+(i : ℤ)*d := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hprior := ih (by omega)
      have hstep := diff i (by omega)
      push_cast
      linear_combination hprior+hstep
  have hd : d=0 := free (a 0) d (fun i hi => (line i hi) ▸ inside i hi)
  intro i hi
  simpa [hd] using line i hi

end Erdos142AffineCells
