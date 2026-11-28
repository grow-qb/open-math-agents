import RestrictedSums

namespace LTS142.Rulers

/-- Read j zero-colored low digits followed by a one-colored stop digit.
The remaining quotient can satisfy a scale-dependent condition H. -/
def branch {P : ℤ} (A : Ruler P) : ℕ → (ℤ → Prop) → ℤ → Prop
  | 0, H, x => A.color x=some 1 ∧ H (x/P)
  | j+1, H, x => A.color x=some 0 ∧ branch A j H (x/P)

theorem branch_some {P : ℤ} (A : Ruler P) {j : ℕ} {H : ℤ → Prop} {x : ℤ}
    (h : branch A j H x) : (A.color x).isSome := by
  cases j with
  | zero => simp [h.1]
  | succ j => simp [h.1]

/-- A countable prefix-free union remains four-free. The first member's
finite branch length bounds the induction even for the infinite union. -/
theorem branches_free {P : ℤ} (hp : 0<P) (A : Ruler P)
    (H : ℕ → ℤ → Prop) (hH : ∀ j, NoFour (H j)) :
    NoFour (fun x => ∃ j : ℕ, branch A j (H j) x) := by
  intro x d hall
  obtain ⟨j,hj⟩ := hall 0
  have hfirst : branch A j (H j) x := by simpa using hj
  clear hj
  induction j generalizing H x d with
  | zero =>
    obtain ⟨e,he⟩ := A.rigid x d fun i => by
      obtain ⟨j,hj⟩ := hall i; exact branch_some A hj
    have hc (i : Fin 4) : A.color (x+(i.val:ℤ)*d)=some 1 := by
      rw [he,show (i.val:ℤ)*(P*e)=P*((i.val:ℤ)*e) by ring,A.periodic]
      exact hfirst.1
    have hz : e=0 := by
      apply hH 0 (x/P) e
      intro i
      obtain ⟨j,hj⟩ := hall i
      cases j with
      | zero => simpa only [he,divide_step hp] using hj.2
      | succ k =>
        have hbad := hj.1
        rw [hc] at hbad
        contradiction
    simp [he,hz]
  | succ k ih =>
    obtain ⟨e,he⟩ := A.rigid x d fun i => by
      obtain ⟨j,hj⟩ := hall i; exact branch_some A hj
    have hc (i : Fin 4) : A.color (x+(i.val:ℤ)*d)=some 0 := by
      rw [he,show (i.val:ℤ)*(P*e)=P*((i.val:ℤ)*e) by ring,A.periodic]
      exact hfirst.1
    have htail (i : Fin 4) : ∃ j : ℕ, branch A j (H (j+1)) (x/P+(i.val:ℤ)*e) := by
      obtain ⟨j,hj⟩ := hall i
      cases j with
      | zero =>
        have hbad := hj.1
        rw [hc] at hbad
        contradiction
      | succ j => exact ⟨j,by simpa only [he,divide_step hp] using hj.2⟩
    have hz := ih (fun j => H (j+1)) (fun j => hH (j+1)) (x/P) e htail hfirst.2
    simp [he,hz]

/-- Lifting a close pair through one prescribed digit color multiplies
its possible separation by at most P after adding one unit of slack. -/
theorem lift_close {P C T D j : ℤ} (hp : 2≤P) (A : Ruler P) (hA : Basis A C)
    (hj : 0≤j) (hj' : j<C) (hT : 4≤T) (H : ℤ → Prop)
    (hH : ∀ t : ℤ, |t|≤T → ClosePair H t D) (t : ℤ) (ht : |t|≤T) :
    ClosePair (fun x => A.color x=some j ∧ H (x/P)) t (P*(D+1)) := by
  obtain ⟨a,b,hs,ha,hb,hd⟩ := hA j hj hj' t
  let u := a%P
  let v := b%P
  let s := a/P+b/P
  have hu : 0≤u ∧ u<P := ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  have hv : 0≤v ∧ v<P := ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  have he : u+v+P*s=t := by
    have ha' := Int.emod_add_mul_ediv a P
    have hb' := Int.emod_add_mul_ediv b P
    dsimp [u,v,s]; nlinarith only [ha',hb',hs]
  have hst : |s|≤T := by
    obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
    apply abs_le.mpr
    constructor
    · by_contra! h
      have cmp := mul_le_mul_of_nonneg_left (show s≤ -T-1 by omega) (show 0≤P by omega)
      have lim := mul_nonneg (show 0≤P-2 by omega) (show 0≤T-1 by omega)
      nlinarith only [cmp,lim,he,ht₁,hu.2,hv.2,hT]
    · by_contra! h
      have cmp := mul_le_mul_of_nonneg_left (show T+1≤s by omega) (show 0≤P by omega)
      have lim := mul_nonneg (show 0≤P-1 by omega) (show 0≤T+1 by omega)
      nlinarith only [cmp,lim,he,ht₂,hu.1,hv.1]
  obtain ⟨c,d,hc,hD,hsum,_,hsep⟩ := hH s hst
  have qa : (u+P*c)/P=c := by
    rw [Int.add_mul_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt hu.1 hu.2,zero_add]
  have qb : (v+P*d)/P=d := by
    rw [Int.add_mul_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt hv.1 hv.2,zero_add]
  refine ⟨u+P*c,v+P*d,⟨?_,by rwa [qa]⟩,⟨?_,by rwa [qb]⟩,?_,?_,?_⟩
  · rw [A.periodic,residue_color]; exact ha
  · rw [A.periodic,residue_color]; exact hb
  · nlinarith only [he,congrArg (fun z : ℤ => P*z) hsum]
  · intro h
    apply hd
    refine ⟨d-c+a/P-b/P,?_⟩
    have ha' := Int.emod_add_mul_ediv a P
    have hb' := Int.emod_add_mul_ediv b P
    dsimp [u,v] at h
    nlinarith only [ha',hb',h]
  · have h := abs_le.mp hsep
    have lo := mul_le_mul_of_nonneg_left h.1 (show 0≤P by omega)
    have hi := mul_le_mul_of_nonneg_left h.2 (show 0≤P by omega)
    rw [abs_le]; constructor <;> nlinarith only [lo,hi,hu.1,hu.2,hv.1,hv.2]

theorem branch_close {P T D : ℤ} (hp : 2≤P) (A : Ruler P) (hA : Basis A 2)
    (hT : 4≤T) (H : ℤ → Prop) (hH : ∀ t : ℤ, |t|≤T → ClosePair H t D)
    (j : ℕ) (t : ℤ) (ht : |t|≤T) :
    ClosePair (branch A j H) t (P^(j+1)*(D+2)-2) := by
  have relax {S : ℤ → Prop} {z h k : ℤ} (a : ClosePair S z h) (hk : h≤k) : ClosePair S z k := by
    obtain ⟨u,v,hu,hv,he,hn,hd⟩ := a
    exact ⟨u,v,hu,hv,he,hn,hd.trans hk⟩
  induction j generalizing t with
  | zero =>
    apply relax (lift_close hp A hA (j:=1) (by decide) (by decide) hT H hH t ht)
    simp; nlinarith only [hp]
  | succ j ih =>
    apply relax (lift_close hp A hA (j:=0) (by decide) (by decide) hT _ ih t ht)
    rw [pow_succ P (j+1)]
    nlinarith only [hp]

end LTS142.Rulers
