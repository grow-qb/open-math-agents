import ThreeRadiusInterval
import DirectionBudget
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorization.Basic

namespace LTS142.Rulers

def SmoothScale (n : ℕ) := ∃ k m : ℕ, n=3^k*7^m

theorem seven_multiplicity (i j : ℕ) : (3^i*7^j).factorization 7=j := by
  rw [Nat.factorization_mul (by positivity) (by positivity)]
  simp [Nat.factorization_pow,show (3:ℕ).factorization 7=0 by exact Nat.factorization_eq_zero_of_not_dvd (by decide),
    Nat.Prime.factorization_self (by decide : Nat.Prime 7)]

/-- Smooth numbers of arbitrarily close ratio, by pigeonholing normalized
powers of seven. Neither a distribution theorem nor logarithms over ℝ
are needed for the upgrade to all interval sizes. -/
theorem smooth_neighbors (H : ℕ) (hH : 0<H) :
    ∃ U V : ℕ, SmoothScale U ∧ SmoothScale V ∧ 0<V ∧ V<U ∧ H*U≤(H+1)*V := by
  let a (i : ℕ) := 3^(Nat.log 3 (7^i))
  have apos (i : ℕ) : 0<a i := by dsimp [a]; positivity
  have bounds (i : ℕ) : a i≤7^i ∧ 7^i<3*a i := by
    refine ⟨Nat.pow_log_le_self _ (by positivity),?_⟩
    have h := Nat.lt_pow_succ_log_self (by decide : 1<3) (7^i)
    simpa [a,pow_succ,Nat.mul_comm] using h
  let key (i : ℕ) := (H*7^i)/(a i)
  have key_range (i : ℕ) : key i<3*H := by
    apply (Nat.div_lt_iff_lt_mul (apos i)).mpr
    have h := Nat.mul_lt_mul_of_pos_left (bounds i).2 hH
    nlinarith only [h]
  let f (i : Fin (3*H+1)) : Fin (3*H) := ⟨key i.val,key_range _⟩
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have eqkey : key i=key j := congrArg Fin.val he
  have bucket (v : ℕ) : key v*a v≤H*7^v ∧ H*7^v<(key v+1)*a v :=
    ⟨Nat.div_mul_le_self ..,(Nat.div_lt_iff_lt_mul (apos v)).mp (Nat.lt_succ_self _)⟩
  have close (i j : ℕ) (he : key i=key j) :
      H*(a j*7^i)≤(H+1)*(a i*7^j) := by
    obtain ⟨_,hi⟩ := bucket i
    obtain ⟨hj,_⟩ := bucket j
    rw [he] at hi
    have h1 := Nat.mul_le_mul_right (a j) hi.le
    have h2 := Nat.mul_le_mul_right (a i) hj
    have h3 := Nat.mul_le_mul_left (a i) (bounds j).1
    nlinarith only [h1,h2,h3]
  have diff : a j*7^i.val≠a i*7^j.val := by
    intro h; apply hne; apply Fin.ext
    have hh := congrArg (fun b : ℕ => b.factorization 7) h
    simpa only [a,seven_multiplicity] using hh
  have smooth (v w : ℕ) : SmoothScale (a v*7^w) := ⟨_,_,rfl⟩
  rcases lt_or_gt_of_ne diff with h|h
  · exact ⟨_,_,smooth _ _,smooth _ _,Nat.mul_pos (apos _) (by positivity),h,close _ _ eqkey.symm⟩
  · exact ⟨_,_,smooth _ _,smooth _ _,Nat.mul_pos (apos _) (by positivity),h,close _ _ eqkey⟩

/-- Consecutive members of a finite geometric mesh straddle every
sufficiently large target; all powers of seven are bounded in terms
of the multiplicative precision alone. -/
theorem smooth_net {H : ℕ} (hH : 0<H) :
    ∃ K C : ℕ, ∀ n : ℕ, K≤n → ∃ k m : ℕ,
      m≤C ∧ n≤3^k*7^m ∧ H*(3^k*7^m)≤(H+1)*n := by
  obtain ⟨U,V,⟨u,b,hu⟩,⟨v,c,hv⟩,hp,hlt,hclose⟩ := smooth_neighbors H hH
  let J := 2*V
  let base := V^J
  have hb : 0<base := pow_pos hp _
  have step : 3*base≤U^J := by
    obtain ⟨w,hw⟩ := Nat.exists_eq_succ_of_ne_zero (show J≠0 by dsimp [J]; omega)
    have h := first_two_terms V 1 w
    simp only [Nat.mul_one] at h
    have hV := Nat.pow_le_pow_left (show V+1≤U by omega) J
    change 3*V^J≤_
    have hJ : (w+1)=2*V := by dsimp [J] at hw; omega
    rw [hw] at hV ⊢
    rw [pow_succ V w] at h ⊢
    change (V+1)^(w+1)≤U^(w+1) at hV
    change 3*(V^w*V)≤U^(w+1)
    have hw2 := congrArg (fun y : ℕ => y*V^w) hJ
    change (w+1)*V^w=(2*V)*V^w at hw2
    nlinarith only [h,hV,hw2]
  refine ⟨base,J*(b+c),?_⟩
  intro n hn
  let t := Nat.log 3 (n/base)
  let F (j : ℕ) := 3^t*V^(J-j)*U^j
  have hdiv : 0<n/base := Nat.div_pos hn hb
  have lo : F 0≤n := by
    have h := Nat.mul_le_mul_right base (Nat.pow_log_le_self 3 hdiv.ne')
    exact (by simpa [F,base,t] using h : F 0≤n/base*base) |>.trans (Nat.div_mul_le_self ..)
  have hi : n≤F J := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1<3) (n/base)
    change n/base<3^(t+1) at h
    have hh := (Nat.div_lt_iff_lt_mul hb).mp h
    have hh' := Nat.mul_le_mul_left (3^t) step
    simp only [F,Nat.sub_self,pow_zero,mul_one]
    rw [pow_succ] at hh; nlinarith only [hh,hh']
  have ex : ∃ j, j≤J ∧ n≤F j := ⟨J,le_rfl,hi⟩
  let j := Nat.find ex
  obtain ⟨hj,hnj⟩ := Nat.find_spec ex
  change j≤J at hj
  change n≤F j at hnj
  have cost : H*F j≤(H+1)*n := by
    cases ej : j with
    | zero => rw [ej] at hnj; rw [le_antisymm lo hnj]; nlinarith only [Nat.zero_le (F 0)]
    | succ i =>
      have hpred : F i<n := by
        by_contra! hh
        exact (Nat.find_min ex (by change i<j; omega)) ⟨by omega,hh⟩
      have hnext : F (i+1)*V=F i*U := by
        have hh : J-i=(J-(i+1))+1 := by omega
        dsimp [F]; rw [hh,pow_succ V,pow_succ U]; ring
      apply Nat.le_of_mul_le_mul_right (c:=V) _ hp
      have h1 := Nat.mul_le_mul_left (F i) hclose
      have h2 := Nat.mul_le_mul_right V (Nat.mul_le_mul_left (H+1) hpred.le)
      nlinarith only [h1,h2,congrArg (H*·) hnext]
  have rep : F j=3^(t+v*(J-j)+u*j)*7^(c*(J-j)+b*j) := by
    dsimp [F]; rw [hu,hv]; simp only [mul_pow,pow_add,pow_mul]; ring
  have hcap := Nat.mul_le_mul_left c (Nat.sub_le J j)
  have hcap' := Nat.mul_le_mul_left b hj
  exact ⟨_,_,by nlinarith only [hcap,hcap'],rep ▸ hnj,rep ▸ cost⟩

end LTS142.Rulers
