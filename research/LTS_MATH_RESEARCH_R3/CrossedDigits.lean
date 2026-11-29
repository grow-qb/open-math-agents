import SelectableRulers

namespace LTS142.Rulers

/-- In the first type the low digit is the output color. In the other
type the high digit is the output color. The complementary digit uses
a buffered auxiliary layer. -/
noncomputable def crossGrid {Q K : ℤ} (hq : 0<Q) (G : Guards Q K) (E : Ruler Q)
    (h : ℤ) : Ruler (Q*Q) :=
  if h%2=0 then stack hq E (guardRuler G ((h/2)/K)) (fun e _ => e)
  else stack hq (guardRuler G ((h/2)%K)) E (fun _ e => e)

theorem carry_quotient {P a b t : ℤ} (hp : 0<P) (h : a+b=t) :
    t/P-1≤a/P+b/P ∧ a/P+b/P≤t/P := by
  have ha := Int.emod_add_mul_ediv a P
  have hb := Int.emod_add_mul_ediv b P
  have hat := Int.emod_nonneg a hp.ne'
  have hbt := Int.emod_nonneg b hp.ne'
  have hau := Int.emod_lt_of_pos a hp
  have hbu := Int.emod_lt_of_pos b hp
  have he : t=(a%P+b%P)+P*(a/P+b/P) := by nlinarith only [ha,hb,h]
  have h₀ := Int.ediv_nonneg (show 0≤a%P+b%P by omega) hp.le
  have h₁ : (a%P+b%P)/P<2 := (Int.ediv_lt_iff_lt_mul hp).mpr (by omega)
  rw [he,Int.add_mul_ediv_left _ _ hp.ne']; omega

/-- Every ordered pair of colors represents every target. -/
def CrossBasis {P : ℤ} (R : Ruler P) (C : ℤ) : Prop :=
  ∀ j l : ℤ, 0≤j → j<C → 0≤l → l<C → ∀ t : ℤ, ∃ a b : ℤ, a+b=t ∧
    R.color a=some j ∧ R.color b=some l ∧ ¬P∣a-b

theorem cross_diagonal {P C : ℤ} {R : Ruler P} (h : CrossBasis R C) : Basis R C :=
  fun j hj hj' t => h j j hj hj' hj hj' t

theorem cross_supply_all {P Q K C J : ℤ} (hp : 0<P) (hq : 0<Q) (hK : 0<K) (hcap : K*K≤C)
    (A : Ruler P) (hA : Paired A C) (G : Guards Q K) (E : Ruler Q) (hE : Available E J) :
    CrossBasis (selectRuler hp A (crossGrid hq G E)) J := by
  intro j u hj hj' hu hu' t
  obtain ⟨e,he₀,heq,hel⟩ := hE j hj hj'
  obtain ⟨f,_,_,hfl⟩ := hE u hu hu'
  let S := t/P
  obtain ⟨i,hi,hi',cover₀⟩ := G.cover (S-e)
  obtain ⟨l,hl,hl',cover₁⟩ := G.cover ((S-e)/Q-f)
  let k := i+K*l
  have hk₀ : 0≤k := by dsimp [k]; positivity
  have hkw : k<K*K := by
    have h := mul_le_mul_of_nonneg_left (show l≤K-1 by omega) hK.le
    dsimp [k]; nlinarith only [hi',h]
  have hki : k%K=i := by dsimp [k]; rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt hi hi']
  have hkl : k/K=l := by
    dsimp [k]; rw [Int.add_mul_ediv_left _ _ hK.ne',Int.ediv_eq_zero_of_lt hi hi',zero_add]
  obtain ⟨a,b,hs,ha,hb⟩ := hA k hk₀ (hkw.trans_le hcap) t
  let τ := a/P+b/P
  let v := (τ-e)/Q-f
  let w := (τ-e)%Q
  have hτ : S-1≤τ ∧ τ≤S := carry_quotient hp hs
  have hv : G.layer l v := by
    apply cover₁
    have hd : |τ-S|≤Q := by rw [abs_le]; omega
    have hh := neighbor_quotient hq hd (S-e)
    have he' : S-e+(τ-S)=τ-e := by ring
    rw [he'] at hh
    dsimp [v]
    simpa only [sub_sub_sub_cancel_right] using hh
  have hw : G.layer i (τ-e) := cover₀ _ (by rw [abs_le]; omega)
  let c := e%Q+Q*v
  let d := (τ-e)%Q+Q*f
  have hc : c+d=τ := by
    have he' := Int.emod_add_mul_ediv (τ-e) Q
    dsimp [c,d,v]; rw [Int.emod_eq_of_lt he₀ heq]
    nlinarith only [he']
  have ha' : (crossGrid hq G E (2*k)).color c=some j := by
    have h₀ : (2*k)%2=0 := by omega
    have h₁ : (2*k)/2=k := by omega
    simp only [crossGrid,h₀,if_true,h₁,hkl,c,stack_value,hel,guard_value G l v hv,joinColor]
  have hb' : (crossGrid hq G E (2*k+1)).color d=some u := by
    have h₀ : (2*k+1)%2≠0 := by omega
    have h₁ : (2*k+1)/2=k := by omega
    simp only [crossGrid,h₀,if_false,h₁,hki,d,stack_value,guard_value G i _ hw,hfl,joinColor]
  have hd : ¬P∣a-b := by
    rintro ⟨u,hu⟩
    have h : a=b+P*u := by omega
    rw [h,A.periodic,hb] at ha
    simp at ha
  refine ⟨a%P+P*c,b%P+P*d,(digits_sum a b c d hc).trans hs,?_,?_,low_nondvd hd⟩
  · rw [selected_value hp A _ a c (2*k) ha]; exact ha'
  · rw [selected_value hp A _ b d (2*k+1) hb]; exact hb'

theorem cross_supply {P Q K C J : ℤ} (hp : 0<P) (hq : 0<Q) (hK : 0<K) (hcap : K*K≤C)
    (A : Ruler P) (hA : Paired A C) (G : Guards Q K) (E : Ruler Q) (hE : Available E J) :
    Basis (selectRuler hp A (crossGrid hq G E)) J :=
  cross_diagonal (cross_supply_all hp hq hK hcap A hA G E hE)

end LTS142.Rulers
