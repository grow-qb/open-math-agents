import AllDirections

set_option maxRecDepth 4000

namespace LTS142.Rulers

theorem first_two_terms (x y n : ℕ) :
    x^(n+1)+(n+1)*y*x^n≤(x+y)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right (x+y) ih
    simp only [pow_succ] at h ⊢
    nlinarith only [h,Nat.zero_le ((n+1)*y^2*x^n)]

theorem failure_halves {q a b : ℕ} (ha : a≤q) (hb : 0<b) (h : q≤b*a) :
    2*(q-a)^b≤q^b := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  let x := q-a
  have hx : x+a=q := Nat.sub_add_cancel ha
  have hh : x≤(n+1)*a := le_trans (Nat.sub_le q a) h
  have hu := Nat.mul_le_mul_right (x^n) hh
  have hl := first_two_terms x a n
  rw [hx] at hl
  change 2*x^(n+1)≤_
  rw [pow_succ] at hl ⊢
  change 2*(x^n*x)≤q^(n+1)
  nlinarith only [hl,hu]

theorem failure_amplified {q a b t V : ℕ} (hq : 0<q) (ha : a≤q) (hb : 0<b)
    (h : q≤b*a) (hv : V<2^t) :
    V*(q-a)^(b*t)<q^(b*t) := by
  have hh := Nat.pow_le_pow_left (failure_halves ha hb h) t
  rw [Nat.mul_pow,← pow_mul,← pow_mul] at hh
  by_cases hz : (q-a)^(b*t)=0
  · rw [hz,mul_zero]; exact pow_pos hq _
  · exact (Nat.mul_lt_mul_of_pos_right hv (Nat.pos_of_ne_zero hz)).trans_le hh

def trialSide (q a : ℕ) : ℕ := 128*(q/a+1)*((Nat.log 2 q).sqrt+1)

theorem affordable_trials {P Q a : ℕ} (hq : 0<Q) (ha : 0<a) (haq : a≤Q)
    (hp : P≤(2*trialSide Q a)^2*squareOverhead (2*trialSide Q a)) :
    (P*Q)^2*(Q^2-a^2)^((trialSide Q a)^2)<(Q^2)^((trialSide Q a)^2) := by
  let l := Nat.log 2 Q
  let c := Q/a+1
  let s := l.sqrt+1
  let D := 2*l+12
  have hqpow : Q<2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hc : c≤2^(l+1) := by dsimp [c]; have := Nat.div_le_self Q a; omega
  have hs : s≤2^(l+1) := by
    dsimp [s]; have := Nat.sqrt_le_self l; have := Nat.log_le_self 2 Q; dsimp [l] at *; omega
  have ht : 2*trialSide Q a≤2^D := calc
    _ = 2^8*c*s := by dsimp [trialSide,c,s,l]; ring
    _ ≤ 2^8*2^(l+1)*2^(l+1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hc) hs
    _ ≤ 2^D := by rw [← pow_add,← pow_add]; apply Nat.pow_le_pow_right (by decide); dsimp [D]; omega
  have hlog := Nat.log_mono_right (b:=2) ht
  rw [Nat.log_pow (by decide : 1<2)] at hlog
  have hroot := (Nat.sqrt_le_self _).trans hlog
  have hpc : P≤2^(140*D+1227) := calc
    _ ≤ _ := hp
    _ ≤ (2^D)^2*2^(138*D+1227) := Nat.mul_le_mul (Nat.pow_le_pow_left ht 2)
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
    _ = _ := by rw [← pow_mul,←pow_add]; exact congrArg (fun e : ℕ => 2^e) (by omega)
  have hv : (P*Q)^2<2^((128*s)^2) := calc
    _ ≤ (2^(140*D+1227)*2^(l+1))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul hpc hqpow.le) 2
    _ = 2^((140*D+1227+(l+1))*2) := by rw [← pow_add,←pow_mul]
    _ < _ := by
      apply Nat.pow_lt_pow_right (by decide)
      have hsq : l<s^2 := Nat.lt_succ_sqrt' l
      dsimp [D]; nlinarith only [hsq]
  have hcover : Q≤c*a := (Nat.div_lt_iff_lt_mul ha).mp (show Q/a<c by dsimp [c]; omega) |>.le
  have hblock := Nat.pow_le_pow_left hcover 2
  rw [Nat.mul_pow] at hblock
  have ht2 : (trialSide Q a)^2=c^2*(128*s)^2 := by dsimp [trialSide,c,s,l]; ring
  rw [ht2]
  have hb : 0<c^2 := pow_pos (Nat.zero_lt_succ _) _
  exact failure_amplified (b:=c^2) (t:=(128*s)^2) (q:=Q^2) (a:=a^2) (V:=(P*Q)^2)
    (pow_pos hq _) (Nat.pow_le_pow_left haq 2) hb hblock hv

end LTS142.Rulers
