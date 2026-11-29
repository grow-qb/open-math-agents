import SelectableRulers
import BufferedLayers

namespace LTS142.Rulers

/-- Repeat a bounded mask with a specified period. -/
def repeatMask (Q : ℤ) (H : ℤ → Prop) (x : ℤ) : Prop :=
  ∃ u : ℤ, H u ∧ Q∣x-u

theorem repeat_periodic (Q : ℤ) (H : ℤ → Prop) (x k : ℤ) :
    repeatMask Q H (x+Q*k) ↔ repeatMask Q H x := by
  constructor
  · rintro ⟨u,hu,c,hc⟩
    exact ⟨u,hu,c-k,by nlinarith only [hc]⟩
  · rintro ⟨u,hu,c,hc⟩
    exact ⟨u,hu,c+k,by nlinarith only [hc]⟩

theorem repeat_rigid {Q L U : ℤ} (hp : 0<Q) (hw : 2*(U-L)<Q)
    (H : ℤ → Prop) (hH : NoFour H) (hbox : ∀ u, H u → L≤u ∧ u≤U)
    (x d : ℤ) (hall : ∀ i : Fin 4, repeatMask Q H (x+(i.val:ℤ)*d)) : Q∣d := by
  obtain ⟨a,ha,ka,ea⟩ := hall 0
  obtain ⟨b,hb,kb,eb⟩ := hall 1
  obtain ⟨c,hc,kc,ec⟩ := hall 2
  obtain ⟨f,hf,kf,ef⟩ := hall 3
  change x+0*d-a=Q*ka at ea
  change x+1*d-b=Q*kb at eb
  change x+2*d-c=Q*kc at ec
  change x+3*d-f=Q*kf at ef
  have vanish {u v w : ℤ} (hu : H u) (hv : H v) (hw' : H w) (hdiv : Q∣u-2*v+w) :
      u-2*v+w=0 := by
    obtain ⟨k,hk⟩ := hdiv
    have h₁ := hbox _ hu
    have h₂ := hbox _ hv
    have h₃ := hbox _ hw'
    have hsmall : -Q<Q*k ∧ Q*k<Q := by omega
    have hn : k<1 := (mul_lt_mul_iff_right₀ hp).mp (by simpa using hsmall.2)
    have hl : -1<k := (mul_lt_mul_iff_right₀ hp).mp (by simpa using hsmall.1)
    rw [hk,show k=0 by omega,mul_zero]
  have h₁ := vanish ha hb hc ⟨-ka+2*kb-kc,by nlinarith only [ea,eb,ec]⟩
  have h₂ := vanish hb hc hf ⟨-kb+2*kc-kf,by nlinarith only [eb,ec,ef]⟩
  have he : b-a=0 := by
    apply hH a (b-a)
    intro i
    fin_cases i
    · simpa using ha
    · convert hb using 1; simp
    · convert hc using 1; simp; omega
    · convert hf using 1; simp; omega
  exact ⟨kb-ka,by nlinarith only [ea,eb,he]⟩

def layerCount (b : ℤ) (n : ℕ) : ℤ := 5*(2^n*((n:ℤ)*(2*b)^2+1))

def sectorWidth (b : ℤ) (n : ℕ) : ℤ := 5*(2*b)^n

def cyclic_guards {b : ℤ} (hb : 0<b) (n : ℕ) :
    Guards (4*sectorWidth b n) (4*layerCount b n) := by
  let W := sectorWidth b n
  let C := layerCount b n
  have hw : 0<W := by dsimp [W,sectorWidth]; positivity
  have hw' : 2<W := by
    have hu : 0<(2*b)^n := by positivity
    dsimp [W,sectorWidth]; omega
  have hc : 0<C := by dsimp [C,layerCount]; positivity
  let H (j : ℤ) := guardedLayer b n (j%C)
  let G (j x : ℤ) := repeatMask (4*W) (H j) (x-W*(j/C))
  refine ⟨G,?_,?_,?_⟩
  · intro j x k; dsimp only [G]
    rw [show x+4*W*k-W*(j/C)=x-W*(j/C)+4*W*k by ring,repeat_periodic]
  · intro j x d hall
    refine repeat_rigid (show 0<4*W by omega) (L:=-1) (U:=W) (by omega)
      (H j) (guarded_free hb n _) ?_ (x-W*(j/C)) d ?_
    · intro u hu
      obtain ⟨v,hv,_,hh⟩ := hu
      have hz := Int.emod_nonneg (j%C) (by decide : (5:ℤ)≠0)
      have hz' := Int.emod_lt_of_pos (j%C) (by decide : (0:ℤ)<5)
      rw [abs_le] at hh; dsimp [W,sectorWidth]; omega
    · intro i
      have hh := hall i
      change repeatMask _ _ (x+(i.val:ℤ)*d-W*(j/C)) at hh
      simpa only [show x+(i.val:ℤ)*d-W*(j/C)=(x-W*(j/C))+(i.val:ℤ)*d by ring] using hh
  · intro x
    let r := x%(4*W)
    let k := r/W
    let y := r%W
    have hr : 0≤r ∧ r<4*W := ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
    have hy : 0≤y ∧ y<W := ⟨Int.emod_nonneg _ hw.ne',Int.emod_lt_of_pos _ hw⟩
    have hk : 0≤k ∧ k<4 := ⟨Int.ediv_nonneg hr.1 hw.le,(Int.ediv_lt_iff_lt_mul hw).mpr hr.2⟩
    obtain ⟨j,hj,hj',near⟩ := guarded_cover hb n hy.1 hy.2
    change j<C at hj'
    let v := j+C*k
    have hv₀ : 0≤v := add_nonneg hj (mul_nonneg hc.le hk.1)
    have hv' : v<4*C := by
      have h := mul_le_mul_of_nonneg_left (show k≤3 by omega) hc.le
      dsimp [v]; omega
    have hvj : v%C=j := by dsimp [v]; rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt hj hj']
    have hvk : v/C=k := by dsimp [v]; rw [Int.add_mul_ediv_left _ _ hc.ne',Int.ediv_eq_zero_of_lt hj hj',zero_add]
    refine ⟨v,hv₀,hv',?_⟩
    intro z hz
    refine ⟨z-x+y,?_,x/(4*W),?_⟩
    · dsimp only [H]; rw [hvj]
      apply near; simpa using hz
    · rw [hvk]
      have h₁ : y+W*k=r := Int.emod_add_mul_ediv ..
      have h₂ : r+4*W*(x/(4*W))=x := Int.emod_add_mul_ediv ..
      omega

end LTS142.Rulers
