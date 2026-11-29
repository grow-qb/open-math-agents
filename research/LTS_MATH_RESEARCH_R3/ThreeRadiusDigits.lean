import RadiusComparison

namespace LTS142.Rulers

/-- Two bounded three-free digit families whose ordinary sums fill twice
the width. The skew bound controls the upper endpoint of the final pair. -/
structure HalfDigits where
  width : ℕ
  skew : ℕ
  accepts : Bool → ℕ → Prop
  bounded : ∀ b x, accepts b x → x≤width
  rigid : ∀ b x y z, accepts b x → accepts b y → accepts b z → x+z=2*y → x=y
  sums : ∀ t, t≤2*width → ∃ u v, accepts false u ∧ accepts true v ∧ u+v=t ∧ v≤u+skew

def ternaryPair : HalfDigits where
  width := 1
  skew := 0
  accepts _ x := x≤1
  bounded _ _ h := h
  rigid _ _ _ _ _ _ _ _ := by omega
  sums t ht := by
    interval_cases t
    · exact ⟨0,0,by decide,by decide,rfl,by decide⟩
    · exact ⟨1,0,by decide,by decide,rfl,by decide⟩
    · exact ⟨1,1,by decide,by decide,rfl,by decide⟩

def septenaryPair : HalfDigits where
  width := 3
  skew := 3
  accepts b x := x=0 ∨ x=(if b then 1 else 2) ∨ x=3
  bounded b x h := by cases b <;> simp at h <;> omega
  rigid b x y z hx hy hz he := by cases b <;> simp at * <;> omega
  sums t ht := by
    interval_cases t
    · exact ⟨0,0,by decide,by decide,rfl,by decide⟩
    · exact ⟨0,1,by decide,by decide,rfl,by decide⟩
    · exact ⟨2,0,by decide,by decide,rfl,by decide⟩
    · exact ⟨3,0,by decide,by decide,rfl,by decide⟩
    · exact ⟨3,1,by decide,by decide,rfl,by decide⟩
    · exact ⟨2,3,by decide,by decide,rfl,by decide⟩
    · exact ⟨3,3,by decide,by decide,rfl,by decide⟩

def trivialPair : HalfDigits where
  width := 0
  skew := 0
  accepts _ x := x=0
  bounded _ _ h := h.le
  rigid _ _ _ _ _ _ _ _ := by omega
  sums t ht := ⟨0,0,rfl,rfl,by omega,by decide⟩

def radix (D : HalfDigits) := 2*D.width+1

theorem combine_rigid (D E : HalfDigits) (b : Bool) (x y z : ℕ)
    (hx : D.accepts b (x%radix D) ∧ E.accepts b (x/radix D))
    (hy : D.accepts b (y%radix D) ∧ E.accepts b (y/radix D))
    (hz : D.accepts b (z%radix D) ∧ E.accepts b (z/radix D)) (he : x+z=2*y) : x=y := by
  let q := radix D
  have hq : 0<q := by dsimp [q,radix]; omega
  have ax := D.bounded _ _ hx.1
  have ay := D.bounded _ _ hy.1
  have az := D.bounded _ _ hz.1
  have hm := congrArg (fun u => u%q) he
  have hl : x%q+z%q<q := by change x%radix D+z%radix D<2*D.width+1; omega
  have hr : y%q+y%q<q := by change y%radix D+y%radix D<2*D.width+1; omega
  change (x+z)%q=(2*y)%q at hm
  rw [two_mul,Nat.add_mod,Nat.add_mod y y,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hr] at hm
  have hxy := D.rigid _ _ _ _ hx.1 hy.1 hz.1 (by simpa only [two_mul] using hm)
  have ex := Nat.mod_add_div x q
  have ey := Nat.mod_add_div y q
  have ez := Nat.mod_add_div z q
  have heq : q*(x/q+z/q)=q*(2*(y/q)) := by
    rw [Nat.mul_add,show q*(2*(y/q))=2*(q*(y/q)) by ring]
    omega
  have high := E.rigid _ _ _ _ hx.2 hy.2 hz.2 (Nat.eq_of_mul_eq_mul_left hq heq)
  change x%q=y%q at hxy
  change x/q=y/q at high
  rw [hxy,high] at ex
  omega

def combine (D E : HalfDigits) : HalfDigits where
  width := D.width+radix D*E.width
  skew := D.skew+radix D*E.skew
  accepts b x := D.accepts b (x%radix D) ∧ E.accepts b (x/radix D)
  bounded b x h := by
    have lo := D.bounded _ _ h.1
    have hi := Nat.mul_le_mul_left (radix D) (E.bounded _ _ h.2)
    have ex := Nat.mod_add_div x (radix D)
    omega
  rigid := combine_rigid D E
  sums t ht := by
    let q := radix D
    have hq : 0<q := by dsimp [q,radix]; omega
    have hr := Nat.mod_lt t hq
    have hf : t/q≤2*E.width := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hq).mpr
      change t<(2*E.width+1)*(radix D)
      have hbound : 2*(D.width+radix D*E.width)+1=(2*E.width+1)*(radix D) := by
        dsimp [radix]; ring
      omega
    obtain ⟨a,b,ha,hb,hs,hw⟩ := D.sums (t%q) (by dsimp [q,radix] at hr; exact Nat.le_of_lt_succ hr)
    obtain ⟨c,d,hc,hd,ht',hv⟩ := E.sums (t/q) hf
    have alo : a<q := by have := D.bounded _ _ ha; dsimp [q,radix]; omega
    have blo : b<q := by have := D.bounded _ _ hb; dsimp [q,radix]; omega
    have calcDigit (u v : ℕ) (hu : u<q) : (u+q*v)%q=u ∧ (u+q*v)/q=v := by
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt hu,zero_add]
      exact ⟨rfl,rfl⟩
    obtain ⟨am,ad⟩ := calcDigit a c alo
    obtain ⟨bm,bd⟩ := calcDigit b d blo
    have te := Nat.mod_add_div t q
    refine ⟨a+q*c,b+q*d,⟨am.symm ▸ ha,ad.symm ▸ hc⟩,⟨bm.symm ▸ hb,bd.symm ▸ hd⟩,?_,?_⟩
    · have H := congrArg (q*·) ht'; rw [Nat.mul_add] at H; omega
    · have H := Nat.mul_le_mul_left q hv; rw [Nat.mul_add] at H; change b+q*d≤a+q*c+(D.skew+q*E.skew); omega

theorem radix_combine (D E : HalfDigits) : radix (combine D E)=radix D*radix E := by
  dsimp [radix,combine]; ring

def ternaryDigits : ℕ → HalfDigits
  | 0 => trivialPair
  | k+1 => combine ternaryPair (ternaryDigits k)

def mixedDigits : ℕ → ℕ → HalfDigits
  | 0,k => ternaryDigits k
  | m+1,k => combine septenaryPair (mixedDigits m k)

theorem pure_dimensions (k : ℕ) : radix (ternaryDigits k)=3^k ∧ (ternaryDigits k).skew=0 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    change radix (combine _ _)=_ ∧ 0+3*(ternaryDigits k).skew=0
    rw [radix_combine,ih.1,ih.2,pow_succ]; exact ⟨Nat.mul_comm ..,by decide⟩

theorem mixed_dimensions (m k : ℕ) :
    radix (mixedDigits m k)=7^m*3^k ∧ 2*(mixedDigits m k).skew+1=7^m := by
  induction m with
  | zero => simpa [mixedDigits,(pure_dimensions k).2] using (pure_dimensions k).1
  | succ m ih =>
    change radix (combine _ _)=_ ∧ 2*(3+7*(mixedDigits m k).skew)+1=_
    rw [radix_combine,ih.1,pow_succ]; change 7*(7^m*3^k)=_ ∧ _
    constructor
    · ring
    · omega

end LTS142.Rulers
