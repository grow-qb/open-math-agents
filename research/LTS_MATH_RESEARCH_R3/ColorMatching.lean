import SquarePaletteBound
import DisjointTrials

namespace LTS142.Rulers
open LTS142.Assignment

theorem color_congr {P : ℕ} (R : Ruler P) {a b : ℤ} (h : (a:ZMod P)=(b:ZMod P)) :
    R.color a=R.color b := by
  obtain ⟨q,hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b P).mp h
  rw [show b=a+(P:ℤ)*q by omega,R.periodic]

/-- For a fixed target, low colors from disjoint halves give T²
vertex-disjoint restricted pairs. Each pair is a positive short multiple
of any prescribed direction invertible modulo the low period. -/
theorem matching_steps {P T : ℕ} [NeZero P] (R : Ruler P) (hR : CrossBasis R (2*(T:ℤ)))
    (x s : ℤ) (u : (ZMod P)ˣ) (hu : (u:ZMod P)=(s:ZMod P)) :
    ∃ (M : Matching (Fin T × Fin T) (ZMod P)) (step : Fin T × Fin T → ℕ),
      ∀ i, 0<step i ∧ step i<P ∧
        ((x+(step i:ℤ)*s:ℤ):ZMod P)=M.left i ∧
        ((x-(step i:ℤ)*s:ℤ):ZMod P)=M.right i ∧
        (R.color (x+(step i:ℤ)*s)).isSome ∧ (R.color (x-(step i:ℤ)*s)).isSome := by
  classical
  let E := Fin T × Fin T
  have choosePair (i : E) : ∃ a b : ℤ, a+b=2*x ∧
      R.color a=some (i.1.val:ℤ) ∧ R.color b=some ((T:ℤ)+i.2.val) ∧ ¬(P:ℤ)∣a-b := by
    have h₁ := i.1.isLt
    have h₂ := i.2.isLt
    exact hR _ _ (by positivity) (by omega) (by positivity) (by omega) (2*x)
  choose a b hs ha hb hd using choosePair
  have right_eq {i j : E} (h : (a i:ZMod P)=(a j:ZMod P)) : (b i:ZMod P)=(b j:ZMod P) := by
    have e (v : E) : (b v:ZMod P)=(2*x:ℤ)-(a v:ZMod P) := by
      have hh : b v=2*x-a v := by have := hs v; omega
      rw [hh,Int.cast_sub]
    rw [e i,e j,h]
  have left_eq {i j : E} (h : (b i:ZMod P)=(b j:ZMod P)) : (a i:ZMod P)=(a j:ZMod P) := by
    have e (v : E) : (a v:ZMod P)=(2*x:ℤ)-(b v:ZMod P) := by
      have hh : a v=2*x-b v := by have := hs v; omega
      rw [hh,Int.cast_sub]
    rw [e i,e j,h]
  have inj {i j : E} (h : (a i:ZMod P)=(a j:ZMod P)) : i=j := by
    have h₁ := color_congr R h
    have h₂ := color_congr R (right_eq h)
    rw [ha,ha] at h₁
    rw [hb,hb] at h₂
    have haeq := Option.some.inj h₁
    have hbeq := Option.some.inj h₂
    apply Prod.ext <;> apply Fin.ext <;> omega
  have sep (i j : E) : (a i:ZMod P)≠(b j:ZMod P) := by
    intro h
    have h' := color_congr R h
    rw [ha,hb] at h'
    have heq := Option.some.inj h'
    have := i.1.isLt; omega
  let M : Matching E (ZMod P) := ⟨fun i => a i,fun i => b i,fun _ _ h => inj h,
    fun _ _ h => inj (left_eq h),sep⟩
  let z (i : E) : ZMod P := ((a i:ZMod P)-(x:ZMod P))*((u⁻¹:(ZMod P)ˣ):ZMod P)
  let step (i : E) := (z i).val
  refine ⟨M,step,?_⟩
  intro i
  have mulz : (step i:ZMod P)*(s:ZMod P)=(a i:ZMod P)-(x:ZMod P) := by
    dsimp [step]; rw [ZMod.natCast_zmod_val,← hu]; dsimp [z]; simp [mul_assoc]
  have hl : ((x+(step i:ℤ)*s:ℤ):ZMod P)=(a i:ZMod P) := by
    push_cast; rw [mulz]; ring
  have hr : ((x-(step i:ℤ)*s:ℤ):ZMod P)=(b i:ZMod P) := by
    have e : b i=2*x-a i := by have := hs i; omega
    rw [e]; push_cast; rw [mulz]; ring
  have hpos : 0<step i := by
    by_contra! hzero
    have hh : step i=0 := by omega
    simp only [hh,Nat.cast_zero,zero_mul,add_zero,sub_zero] at hl hr
    exact sep i i (hl.symm.trans hr)
  refine ⟨hpos,ZMod.val_lt _,hl,hr,?_,?_⟩
  · rw [color_congr R hl,ha]; rfl
  · rw [color_congr R hr,hb]; rfl

end LTS142.Rulers
