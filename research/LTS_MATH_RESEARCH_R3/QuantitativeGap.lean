import UniformGap
import IntervalConstruction

namespace LTS142.Gap
open Finset

/-- A dyadic consequence of the explicit four-free digit construction. -/
theorem square_scale_four {s : ℕ} (hs : 16≤s) :
    2^(2*s^2)≤2^(12*s)*extrem 4 (2^(2*s^2)) := by
  let L := 2^(2*s^2)
  let u := 2^(2*s)
  have hs' : s-1+1=s := by omega
  have fit : L≤(18*u+9)^((s-1)+1) := by
    rw [hs']
    have he : 2*s^2=(2*s)*s := by ring
    dsimp [L]; rw [he,pow_mul]
    exact Nat.pow_le_pow_left (by change u≤18*u+9; omega) _
  have raw := LTS142.TwoArc.radix_interval_bound L u (s-1) fit
  rw [hs'] at raw
  have hu : 0<u := by dsimp [u]; positivity
  have hrad : 18*u+9≤2^(2*s+5) := by rw [pow_add]; change 18*u+9≤u*32; omega
  have hn : s≤2^s := Nat.le_of_lt (Nat.lt_two_pow_self (n:=s))
  have hband : 8*s*(18*u+9)^2+1≤2^(5*s+14) := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hn) (Nat.pow_le_pow_left hrad 2)
    rw [show (8:ℕ)=2^3 by decide,←pow_add,←pow_mul,←pow_add] at h
    have he : 3+s+(2*s+5)*2=5*s+13 := by omega
    rw [he] at h
    calc
      _ ≤ 2^(5*s+13)+1 := Nat.add_le_add_right h 1
      _ ≤ _ := by
        rw [show 5*s+14=5*s+13+1 by omega,pow_succ (2:ℕ) (5*s+13)]
        have hz : 0<2^(5*s+13) := by positivity
        omega
  have hnine := Nat.pow_le_pow_left (show (9:ℕ)≤2^4 by decide) s
  rw [←pow_mul] at hnine
  have hh := Nat.mul_le_mul hnine hband
  rw [←pow_add] at hh
  have hcost := hh.trans (Nat.pow_le_pow_right (by decide : 0<2) (show 4*s+(5*s+14)≤12*s by omega))
  have go := Nat.mul_le_mul_right (extrem 4 L) hcost
  have first : L≤L*5^s := Nat.le_mul_of_pos_right _ (by positivity)
  exact (first.trans raw).trans go

/-- A uniform bound for a moving, superpolynomial additive separation.
The hypotheses involve only the scale, X and the actual Roth number. -/
theorem exponential_gap {s X : ℕ} (hs : 16≤s) (hx : 2^(4*s^2)≤X)
    (hr : 2^(17*s)*extrem 3 (2*X)≤X) (a : ℕ) :
    2^s*(badWindow (2^(s^2)) a X).card≤X := by
  let L := 2^(2*s^2)
  let B := 2^(2*s^2-15*s)
  let G := 2^(s^2)
  have hl : 0<L := by dsimp [L]; positivity
  have hb : 0<B := by dsimp [B]; positivity
  have hs2 : 15*s≤s^2 := by nlinarith only [Nat.mul_le_mul_right s hs]
  have split : B*2^(15*s)=L := by
    dsimp [B,L]; rw [←pow_add]; congr 1; omega
  have gsmall : G≤B := Nat.pow_le_pow_right (by decide) (by omega)
  have lr := square_scale_four hs
  change L≤2^(12*s)*extrem 4 L at lr
  have twoB : 2*B≤extrem 4 L := by
    apply Nat.le_of_mul_le_mul_left (c:=2^(12*s)) _ (by positivity)
    have he : 2^(12*s)*2≤2^(15*s) := by
      rw [←pow_succ]; apply Nat.pow_le_pow_right (by decide); omega
    have h := Nat.mul_le_mul_right B he
    nlinarith only [h,split,lr]
  have hbudget : G+B≤extrem 4 L+1 := by omega
  have hmain := uniform_gap_bound hl hbudget a X
  have Lsquare : L*L≤X := by
    dsimp [L]; rw [←pow_add,show 2*s^2+2*s^2=4*s^2 by ring]; exact hx
  have low : 8*2^s≤L := by
    dsimp [L]; rw [show (8:ℕ)=2^3 by decide,←pow_add]
    apply Nat.pow_le_pow_right (by decide); omega
  have h2L : 2*L≤X := by
    have ht : 0<2^s := by positivity
    have h := Nat.mul_le_mul_right L (show 2≤L by omega)
    omega
  have roth : extrem 3 (X+2*L)≤extrem 3 (2*X) := by
    simp only [extrem,Erdos142Ambient.official_r3_eq]
    exact rothNumberNat.monotone (by omega)
  let R := extrem 3 (2*X)
  have pref : 2*(2^s*(2*L+1))≤X := by
    have hm := Nat.mul_le_mul_right L low
    have ht := Nat.mul_le_mul_left (2^s) (show 1≤L by omega)
    nlinarith only [hm,ht,Lsquare]
  have rest : 2*(2^s*(2*L*R))≤B*X := by
    have hh := Nat.mul_le_mul_left B hr
    have cost : 4*2^s*2^(15*s)≤2^(17*s) := by
      rw [show (4:ℕ)=2^2 by decide,←pow_add,←pow_add]
      apply Nat.pow_le_pow_right (by decide); omega
    have mult := Nat.mul_le_mul_right (B*R) cost
    have eq := congrArg (fun v : ℕ => 4*2^s*v*R) split
    change B*(2^(17*s)*R)≤B*X at hh
    change 4*2^s*(B*2^(15*s))*R=4*2^s*L*R at eq
    nlinarith only [mult,eq,hh]
  have hc := Nat.mul_le_mul_left (2*2^s) hmain
  have he := Nat.mul_le_mul_left (2*2^s*(2*L)) roth
  have hpf := Nat.mul_le_mul_left B pref
  change 2^s*(badWindow G a X).card≤X
  apply Nat.le_of_mul_le_mul_left (c:=2*B) _ (by positivity)
  change 2*2^s*(2*L)*extrem 3 (X+2*L)≤2*2^s*(2*L)*R at he
  nlinarith only [hc,he,hpf,rest]

end LTS142.Gap
