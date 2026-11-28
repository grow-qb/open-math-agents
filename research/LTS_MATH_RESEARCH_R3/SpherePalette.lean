import PeriodicRuler

/-! The classical carry-free sphere coloring with both half-digit choices
available. It supplies an explicit coloring of the entire upper interval. -/
namespace LTS142.Rulers

def flag (b x : ℤ) := (x%(2*b))/b

def signature (b : ℤ) : ℕ → ℤ → ℤ
  | 0, _ => 0
  | n+1, x => flag b x+2*signature b n (x/(2*b))

def moment (b : ℤ) : ℕ → ℤ → ℤ
  | 0, _ => 0
  | n+1, x => (x%(2*b))^2+moment b n (x/(2*b))

theorem flag_range {b : ℤ} (hb : 0<b) (x : ℤ) :
    0≤flag b x ∧ flag b x<2 := by
  have h := Int.emod_nonneg x (show 2*b≠0 by omega)
  exact ⟨Int.ediv_nonneg h hb.le,(Int.ediv_lt_iff_lt_mul hb).mpr (Int.emod_lt_of_pos x (by omega))⟩

theorem signature_range {b : ℤ} (hb : 0<b) (n : ℕ) (x : ℤ) :
    0≤signature b n x ∧ signature b n x<2^n := by
  induction n generalizing x with
  | zero => simp [signature]
  | succ n ih =>
    have h := ih (x/(2*b))
    have f := flag_range hb x
    simp only [signature,pow_succ]
    omega

theorem moment_range {b : ℤ} (hb : 0<b) (n : ℕ) (x : ℤ) :
    0≤moment b n x ∧ moment b n x≤(n:ℤ)*(2*b)^2 := by
  induction n generalizing x with
  | zero => simp [moment]
  | succ n ih =>
    have h := ih (x/(2*b))
    have lo := Int.emod_nonneg x (show 2*b≠0 by omega)
    have hi := Int.emod_lt_of_pos x (show 0<2*b by omega)
    have hs := pow_le_pow_left₀ lo hi.le 2
    simp only [moment,Nat.cast_succ]
    constructor
    · exact add_nonneg (sq_nonneg _) h.1
    · nlinarith only [hs,h.2]

theorem signature_decode {b x y : ℤ} (hb : 0<b) {n : ℕ}
    (h : signature b (n+1) x=signature b (n+1) y) :
    flag b x=flag b y ∧ signature b n (x/(2*b))=signature b n (y/(2*b)) := by
  have h₀ := flag_range hb x
  have h₁ := flag_range hb y
  simp only [signature] at h
  omega

theorem ordinary_digit {b x y z : ℤ} (hb : 0<b) (h : x+z=2*y)
    (hf : flag b x=flag b y) (hg : flag b z=flag b y) :
    x%(2*b)+z%(2*b)=2*(y%(2*b)) ∧ x/(2*b)+z/(2*b)=2*(y/(2*b)) := by
  let P := 2*b
  have hP : 0<P := by dsimp [P]; omega
  have loc (v : ℤ) : b*flag b v≤v%P ∧ v%P<b*flag b v+b := by
    have he := Int.emod_add_mul_ediv (v%P) b
    have hl := Int.emod_nonneg (v%P) hb.ne'
    have hu := Int.emod_lt_of_pos (v%P) hb
    change b*((v%P)/b)≤v%P ∧ v%P<b*((v%P)/b)+b
    omega
  have lx := loc x
  have ly := loc y
  have lz := loc z
  rw [hf] at lx
  rw [hg] at lz
  let k := 2*(y/P)-x/P-z/P
  have hh : x%P+z%P-2*(y%P)=P*k := by
    have hx := Int.emod_add_mul_ediv x P
    have hy := Int.emod_add_mul_ediv y P
    have hz := Int.emod_add_mul_ediv z P
    dsimp [k]; nlinarith only [hx,hy,hz,h]
  have ht : -P<P*k ∧ P*k<P := by
    rw [← hh]
    change -(2*b)<_ ∧ _<2*b
    omega
  have hk : k=0 := by
    by_contra! he
    rcases lt_or_gt_of_ne he with neg|pos
    · have hle := mul_le_mul_of_nonneg_left (show k≤-1 by omega) hP.le
      linarith
    · have hle := mul_le_mul_of_nonneg_left (show 1≤k by omega) hP.le
      linarith
  rw [hk,mul_zero] at hh
  change x%P+z%P=2*(y%P) ∧ x/P+z/P=2*(y/P)
  dsimp only [k] at hk
  omega

theorem quotient_box {P x : ℤ} (hp : 0<P) {n : ℕ} (hl : 0≤x) (hu : x<P^(n+1)) :
    0≤x/P ∧ x/P<P^n :=
  ⟨Int.ediv_nonneg hl hp.le,(Int.ediv_lt_iff_lt_mul hp).mpr (by rwa [← pow_succ])⟩

theorem moment_convex {b : ℤ} (hb : 0<b) (n : ℕ) {x y z : ℤ}
    (hx : 0≤x ∧ x<(2*b)^n) (hy : 0≤y ∧ y<(2*b)^n) (hz : 0≤z ∧ z<(2*b)^n)
    (h : x+z=2*y) (hs : signature b n x=signature b n y)
    (ht : signature b n z=signature b n y) :
    2*moment b n y≤moment b n x+moment b n z ∧
      (moment b n x+moment b n z=2*moment b n y → x=z) := by
  induction n generalizing x y z with
  | zero =>
    simp only [pow_zero] at hx hz
    simp only [moment]; omega
  | succ n ih =>
    have hp : 0<2*b := by omega
    obtain ⟨fx,sx⟩ := signature_decode hb hs
    obtain ⟨fz,sz⟩ := signature_decode hb ht
    obtain ⟨hd,hq⟩ := ordinary_digit hb h fx fz
    obtain ⟨hpos,heq⟩ := ih (quotient_box hp hx.1 hx.2) (quotient_box hp hy.1 hy.2)
      (quotient_box hp hz.1 hz.2) hq sx sz
    have hsq : 2*((x%(2*b))^2+(z%(2*b))^2-2*(y%(2*b))^2)=(x%(2*b)-z%(2*b))^2 := by
      nlinarith only [congrArg (fun v:ℤ => v^2) hd]
    simp only [moment]
    constructor
    · nlinarith only [hpos,hsq,sq_nonneg (x%(2*b)-z%(2*b))]
    · intro he
      have hzero : (x%(2*b)-z%(2*b))^2=0 := by
        nlinarith only [hsq,hpos,he,sq_nonneg (x%(2*b)-z%(2*b))]
      have he' : x%(2*b)=z%(2*b) := by
        have hh := sq_eq_zero_iff.mp hzero
        omega
      have hq' := heq (by nlinarith only [hsq,hzero,he])
      have hx' := Int.emod_add_mul_ediv x (2*b)
      have hz' := Int.emod_add_mul_ediv z (2*b)
      rw [he',hq'] at hx'; omega

def sphereColor (b : ℤ) (n : ℕ) (x : ℤ) : ℤ :=
  signature b n x+(2:ℤ)^n*moment b n x

theorem sphere_range {b : ℤ} (hb : 0<b) (n : ℕ) (x : ℤ) :
    0≤sphereColor b n x ∧ sphereColor b n x<2^n*((n:ℤ)*(2*b)^2+1) := by
  have hs := signature_range hb n x
  have hm := moment_range hb n x
  have hp : 0<(2:ℤ)^n := by positivity
  unfold sphereColor
  exact ⟨add_nonneg hs.1 (mul_nonneg hp.le hm.1),by nlinarith only [hs.2,mul_le_mul_of_nonneg_left hm.2 hp.le]⟩

theorem sphere_decode {b x y : ℤ} (hb : 0<b) {n : ℕ} (he : sphereColor b n x=sphereColor b n y) :
    signature b n x=signature b n y ∧ moment b n x=moment b n y := by
  have hx := signature_range hb n x
  have hy := signature_range hb n y
  have hp : 0<(2:ℤ)^n := by positivity
  unfold sphereColor at he
  have hm := congrArg (fun v:ℤ => v%2^n) he
  rw [Int.add_mul_emod_self_left,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hx.1 hx.2,
    Int.emod_eq_of_lt hy.1 hy.2] at hm
  rw [hm] at he
  exact ⟨hm,mul_left_cancel₀ hp.ne' (add_left_cancel he)⟩

theorem sphere_rigid {b : ℤ} (hb : 0<b) {n : ℕ} {x y z : ℤ}
    (hx : 0≤x ∧ x<(2*b)^n) (hy : 0≤y ∧ y<(2*b)^n) (hz : 0≤z ∧ z<(2*b)^n)
    (he : x+z=2*y) (hs : sphereColor b n x=sphereColor b n y)
    (ht : sphereColor b n z=sphereColor b n y) : x=z := by
  obtain ⟨hs₁,hs₂⟩ := sphere_decode hb hs
  obtain ⟨ht₁,ht₂⟩ := sphere_decode hb ht
  exact (moment_convex hb n hx hy hz he hs₁ ht₁).2 (by rw [hs₂,ht₂]; ring)

end LTS142.Rulers
