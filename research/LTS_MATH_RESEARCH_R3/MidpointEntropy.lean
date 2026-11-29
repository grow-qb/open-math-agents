import GibbsTilt

namespace LTS142.Entropy
open Finset Real LTS142.Rulers

def MidpointAffine (A : Finset ℕ) (g : ℕ → ℝ) := ∀ x∈A, ∀ d : ℕ, 0<d → d≤x →
  x-d∈A → x+d∈A → g (x-d)+g (x+d)=2*g x

/-- Each pair may use its own bounded midpoint-preserving observable. -/
def Separates (A : Finset ℕ) (Q : ℝ) := ∀ x∈A, ∀ d : ℕ, 0<d → d≤x → x-d∈A → x+d∈A →
  ∃ f : ℕ → ℝ, MidpointAffine A f ∧ (∀ v∈A, 0≤f v ∧ f v≤Q) ∧ 2≤f (x+d)-f (x-d)

def values (A : Finset ℕ) (x : ℕ) : Set ℝ :=
  {z | ∃ g : ℕ → ℝ, MidpointAffine A g ∧ g x-Real.log (mass A g)=z}

noncomputable def envelope (A : Finset ℕ) (x : ℕ) := sSup (values A x)

theorem zero_value (A : Finset ℕ) (x : ℕ) : -Real.log (A.card:ℝ)∈values A x := by
  exact ⟨fun _ => 0,by simp [MidpointAffine],by simp [mass]⟩

theorem value_upper {A : Finset ℕ} {x : ℕ} (hx : x∈A) : ∀ z∈values A x, z≤0 := by
  rintro _ ⟨g,_,rfl⟩
  have le := single_le_sum (s:=A) (f:=fun y => exp (g y)) (fun _ _ => (exp_pos _).le) hx
  have lh := Real.log_le_log (exp_pos _) le
  rw [Real.log_exp] at lh
  change g x≤Real.log (mass A g) at lh; linarith

theorem envelope_bounds {A : Finset ℕ} {x : ℕ} (hx : x∈A) :
    -Real.log (A.card:ℝ)≤envelope A x ∧ envelope A x≤0 := by
  exact ⟨le_csSup ⟨0,value_upper hx⟩ (zero_value A x),csSup_le ⟨_,zero_value A x⟩ (value_upper hx)⟩

theorem tilt_affine {A : Finset ℕ} {g f : ℕ → ℝ} (hg : MidpointAffine A g) (hf : MidpointAffine A f)
    (t μ : ℝ) : MidpointAffine A (fun x => g x+t*(f x-μ)) := by
  intro x hx d hd hd' ha hb
  have h := hg x hx d hd hd' ha hb
  have v := congrArg (t*·) (hf x hx d hd hd' ha hb)
  change g (x-d)+t*(f (x-d)-μ)+(g (x+d)+t*(f (x+d)-μ))=2*(g x+t*(f x-μ))
  nlinarith only [h,v]

theorem envelope_edge {A : Finset ℕ} {Q t : ℝ} (sep : Separates A Q) (ht : 0<t)
    (small : t*Q≤1) (cost : 2*t^2*Q^2≤t) {x d : ℕ} (hx : x∈A) (hd : 0<d)
    (hd' : d≤x) (ha : x-d∈A) (hb : x+d∈A) :
    2*envelope A x+t≤envelope A (x-d)+envelope A (x+d) := by
  obtain ⟨f,hf,rangef,hgap⟩ := sep x hx d hd hd' ha hb
  have bd : envelope A x≤(envelope A (x-d)+envelope A (x+d)-t)/2 := by
    apply csSup_le ⟨_,zero_value A x⟩
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨μ,plus,minus⟩ := two_tilts ⟨x,hx⟩ g f ht.le small rangef
    have ga : MidpointAffine A (fun y => g y-t*(f y-μ)) := by
      simpa only [neg_mul,sub_eq_add_neg] using tilt_affine hg hf (-t) μ
    have a := le_csSup (s:=values A (x-d)) ⟨0,value_upper ha⟩
      (show g (x-d)-t*(f (x-d)-μ)-Real.log (mass A (fun y => g y-t*(f y-μ)))∈values A (x-d) from
        ⟨_,ga,rfl⟩)
    have b := le_csSup (s:=values A (x+d)) ⟨0,value_upper hb⟩
      (show g (x+d)+t*(f (x+d)-μ)-Real.log (mass A (fun y => g y+t*(f y-μ)))∈values A (x+d) from
        ⟨_,tilt_affine hg hf t μ,rfl⟩)
    change _≤envelope A (x-d) at a
    change _≤envelope A (x+d) at b
    nlinarith only [a,b,plus,minus,cost,mul_le_mul_of_nonneg_left hgap ht.le,hg x hx d hd hd' ha hb]
  linarith only [bd]

/-- The Gibbs envelope supplies a dimension-free bound on the optimal
midpoint-walk lifetime. The observables may vary from one edge to another. -/
theorem entropy_lifetime {A : Finset ℕ} {Q : ℝ} (hq : 1≤Q) (hs : Separates A Q) :
    ∀ x∈A, lifetime A x≤4*Q^2*Real.log (A.card:ℝ) := by
  let t := 1/(2*Q^2)
  have hpos : 0<Q := by linarith
  have ht : 0<t := by dsimp [t]; positivity
  have eq : t*(2*Q^2)=1 := by dsimp [t]; field_simp
  have small : t*Q≤1 := by
    have low : Q≤2*Q^2 := by nlinarith only [hq,mul_le_mul_of_nonneg_left hq hpos.le]
    nlinarith only [mul_le_mul_of_nonneg_left low ht.le,eq]
  have cost : 2*t^2*Q^2≤t := by nlinarith only [congrArg (t*·) eq]
  let C := 4*Q^2
  have hC : 0≤C := by dsimp [C]; positivity
  have unit : C*t=2 := by dsimp [C]; nlinarith only [eq]
  let U (x : ℕ) := -C*envelope A x
  have adm : admissible A U := by
    constructor
    · intro x hx; exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hC) (envelope_bounds hx).2
    · intro x hx d hd hd' ha hb
      have ed := mul_le_mul_of_nonneg_left (envelope_edge hs ht small cost hx hd hd' ha hb) hC
      dsimp only [U]; nlinarith only [ed,unit]
  intro x hx; apply (lifetime_le adm hx).trans
  have low := mul_le_mul_of_nonneg_left (envelope_bounds hx).1 hC
  change -C*envelope A x≤C*Real.log (A.card:ℝ); linarith only [low]

theorem entropy_mean {A : Finset ℕ} {Q : ℝ} (hq : 1≤Q) (hs : Separates A Q) :
    meanLifetime A≤4*Q^2*Real.log (A.card:ℝ) := by
  rcases A.eq_empty_or_nonempty with rfl|hne
  · simp [meanLifetime]
  have hc : (0:ℝ)<A.card := by exact_mod_cast card_pos.mpr hne
  apply (div_le_iff₀ hc).mpr
  have h := sum_le_sum (entropy_lifetime hq hs)
  simpa [mul_comm (4*Q^2*Real.log (A.card:ℝ))] using h

end LTS142.Entropy
