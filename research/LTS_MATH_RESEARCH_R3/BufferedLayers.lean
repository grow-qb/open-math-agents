import SpherePalette
import LocalMidpointBasis
import ModularSeed

namespace LTS142.Rulers

def guardedLayer (b : ℤ) (n : ℕ) (j z : ℤ) : Prop :=
  ∃ u : ℤ, (0≤u ∧ u<(2*b)^n) ∧ sphereColor b n u=j/5 ∧ |z-(5*u+j%5)|≤1

theorem guarded_free {b : ℤ} (hb : 0<b) (n : ℕ) (j : ℤ) : NoFour (guardedLayer b n j) := by
  intro x d hall
  obtain ⟨u,hu,cu,au⟩ := hall 0
  obtain ⟨v,hv,cv,av⟩ := hall 1
  obtain ⟨w,hw,cw,aw⟩ := hall 2
  obtain ⟨z,hz,cz,az⟩ := hall 3
  change |x+0*d-(5*u+j%5)|≤1 at au
  change |x+1*d-(5*v+j%5)|≤1 at av
  change |x+2*d-(5*w+j%5)|≤1 at aw
  change |x+3*d-(5*z+j%5)|≤1 at az
  rw [abs_le] at au av aw az
  have h₁ : u=w := sphere_rigid hb hu hv hw (by omega) (cu.trans cv.symm) (cw.trans cv.symm)
  have h₂ : v=z := sphere_rigid hb hv hw hz (by omega) (cv.trans cw.symm) (cz.trans cw.symm)
  omega

theorem guarded_cover {b : ℤ} (hb : 0<b) (n : ℕ) {y : ℤ}
    (hy : 0≤y) (hy' : y<5*(2*b)^n) :
    ∃ j : ℤ, 0≤j ∧ j<5*(2^n*((n:ℤ)*(2*b)^2+1)) ∧
      ∀ z : ℤ, |z-y|≤1 → guardedLayer b n j z := by
  let u := y/5
  let h := y%5
  let c := sphereColor b n u
  have hu : 0≤u ∧ u<(2*b)^n := by dsimp [u]; omega
  have hh : 0≤h ∧ h<5 := by dsimp [h]; omega
  have hc := sphere_range hb n u
  change 0≤c ∧ c<_ at hc
  refine ⟨h+5*c,by omega,by omega,?_⟩
  intro z hz
  refine ⟨u,hu,?_,?_⟩
  · change c=(h+5*c)/5
    omega
  · have hmod : (h+5*c)%5=h := by omega
    rw [hmod,show 5*u+h=y by dsimp [u,h]; omega]
    exact hz

/-- Finite, constructive local midpoint covering. Every interior target,
whether or not selected, has neighboring witnesses at a uniformly bounded
radius in a single four-term-free integer set. -/
theorem finite_local_basis {b : ℤ} (hb : 0<b) (n m : ℕ)
    (hc : 5*(2^n*((n:ℤ)*(2*b)^2+1))≤2^(m+1)) :
    ∃ S : ℤ → Prop, NoFour S ∧
      ∀ x : ℤ, 0≤x → x<5*(2*b)^n*6241^(m+1) →
        ∃ d : ℤ, 0<d ∧ d<6241^(m+1) ∧ S (x-d) ∧ S (x+d) := by
  obtain ⟨A,hA⟩ := many_rulers m
  have hp : 0<(6241:ℤ)^(m+1) := by positivity
  refine ⟨attached A (guardedLayer b n),attached_free hp A _ (guarded_free hb n),?_⟩
  intro x hx hx'
  apply attached_local hp A hA
  obtain ⟨j,hj,hj',h⟩ := guarded_cover hb n (Int.ediv_nonneg hx hp.le) ((Int.ediv_lt_iff_lt_mul hp).mpr hx')
  exact ⟨j,hj,hj'.trans_le hc,h⟩

end LTS142.Rulers
