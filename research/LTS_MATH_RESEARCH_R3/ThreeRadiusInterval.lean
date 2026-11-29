import ThreeRadiusDigits

namespace LTS142.Rulers
open Finset

theorem three_interior_missing {N B : ℕ} {A : Finset ℕ}
    (hf : (A:Set ℕ).IsAPOfLengthFree (3:ℕ))
    (cover : ∀ x, B≤x → x+B≤N → ∃ d, 0<d ∧ d<B ∧ x-d∈A ∧ x+d∈A)
    {x : ℕ} (hl : B≤x) (hu : x+B≤N) : x∉A := by
  intro hx
  obtain ⟨d,hd,hr,ha,hb⟩ := cover x hl hu
  apply (Erdos142Ambient.official_free_iff _ 3 (by decide)).mp hf (x-d) d hd
  intro i hi
  interval_cases i
  · simpa using ha
  · change x-d+1*d∈A; rwa [show x-d+1*d=x by omega]
  · change x-d+2*d∈A; rwa [show x-d+2*d=x+d by omega]

/-- Optimal leading lower bound, including the endpoint correction. -/
theorem three_radius_lower (N : ℕ) : N+2≤3*localRadius 3 N := by
  let B := localRadius 3 N
  obtain ⟨hB,A,_,hf,cover⟩ := radius_spec 3 N
  change N+2≤3*B
  by_contra! h
  obtain ⟨d,hd,hu,_,hb⟩ := cover B (by omega) (by omega)
  exact three_interior_missing hf cover (by omega) (by omega) hb

theorem feasible_shorten {k N M B : ℕ} (hl : M≤N) (h : Feasible k N B) : Feasible k M B := by
  obtain ⟨hB,A,hA,hf,cover⟩ := h
  let S := A.filter (·≤M)
  refine ⟨hB,S,?_,?_,?_⟩
  · intro y hy
    obtain ⟨hy,ht⟩ := mem_filter.mp hy
    exact mem_Icc.mpr ⟨(mem_Icc.mp (hA hy)).1,ht⟩
  · intro t ht hh
    exact hf t (fun i hi => (mem_filter.mp (ht hi)).1) hh
  · intro x hx ht
    obtain ⟨d,hd,hr,ha,hb⟩ := cover x hx (by omega)
    exact ⟨d,hd,hr,mem_filter.mpr ⟨ha,by omega⟩,mem_filter.mpr ⟨hb,by omega⟩⟩

theorem radius_shorten {k N M : ℕ} (hl : M≤N) : localRadius k M≤localRadius k N :=
  least_radius (feasible_shorten hl (radius_spec k N))

def pairLayer (D : HalfDigits) (x : ℕ) : Prop :=
  (∃ u, D.accepts false u ∧ x=1+u) ∨ (∃ v, D.accepts true v ∧ x=2*D.width+3+v)

theorem pairLayer_rigid (D : HalfDigits) (x y z : ℕ)
    (hx : pairLayer D x) (hy : pairLayer D y) (hz : pairLayer D z) (he : x+z=2*y)
    (hxy : x≤y) (hyz : y≤z) : x=y := by
  rcases hx with ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩ <;> rcases hy with ⟨b,hb,rfl⟩|⟨b,hb,rfl⟩ <;>
    rcases hz with ⟨c,hc,rfl⟩|⟨c,hc,rfl⟩ <;>
    have ha' := D.bounded _ _ ha <;> have hb' := D.bounded _ _ hb <;> have hc' := D.bounded _ _ hc
  all_goals first | omega | exact congrArg (_+·) (D.rigid _ _ _ _ ha hb hc (by omega))

/-- Two separated three-free families cover every permitted midpoint. -/
theorem three_radius_witness (D : HalfDigits) :
    Feasible 3 (3*D.width+4) (D.width+2+D.skew) := by
  classical
  let M := D.width
  let A := (Icc 1 (3*M+4)).filter (pairLayer D)
  refine ⟨by omega,A,filter_subset _ _,?_,?_⟩
  · apply (Erdos142Ambient.official_free_iff _ 3 (by decide)).mpr
    intro x d hd hall
    have layer (j : ℕ) (hj : j<3) := (mem_filter.mp (show x+j*d∈A from hall j hj)).2
    have h := pairLayer_rigid D x (x+d) (x+2*d) (by simpa using layer 0 (by decide))
      (by simpa using layer 1 (by decide)) (layer 2 (by decide)) (by omega) (by omega) (by omega)
    omega
  · intro x hlow hhigh
    let r := x-(M+2)
    have hr : r≤M := by dsimp [r,M] at *; omega
    obtain ⟨u,v,hu,hv,hs,hsk⟩ := D.sums (2*r) (by omega)
    have hu' := D.bounded _ _ hu
    have hv' := D.bounded _ _ hv
    let d := (2*M+3+v)-x
    have hx : x=M+2+r := by dsimp [r,M] at *; omega
    have ed : x+d=2*M+3+v ∧ x-d=1+u := by dsimp [d,M] at *; omega
    refine ⟨d,by dsimp [d,M] at *; omega,by dsimp [d,M] at *; omega,?_,?_⟩
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by dsimp [M] at *; omega⟩,Or.inl ⟨u,hu,ed.2⟩⟩
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by dsimp [M] at *; omega⟩,Or.inr ⟨v,hv,ed.1⟩⟩

/-- At the pure ternary sizes the lower endpoint correction is exact. -/
theorem exact_ternary_radius (k : ℕ) :
    localRadius 3 (3*(ternaryDigits k).width+4)=(ternaryDigits k).width+2 := by
  have h := least_radius (three_radius_witness (ternaryDigits k))
  rw [(pure_dimensions k).2,Nat.add_zero] at h
  have hl := three_radius_lower (3*(ternaryDigits k).width+4)
  omega

end LTS142.Rulers
