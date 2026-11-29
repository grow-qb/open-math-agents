import DensityDrops

namespace LTS142.Gap
open Finset Filter LTS142.Rulers

theorem block_behrend {u t m : ℕ} (hm : 1≤m) (hu : 1048576*(m+1)≤u)
    (ht : t≤2*m*u) : 128*depth (2^t)+4≤u := by
  let s := t.sqrt
  have hs : s^2≤t := Nat.sqrt_le' _
  have large : 264≤u := by omega
  have he : 128*(s+1)+4≤u := by
    by_contra! h
    have bad : u≤256*s := by omega
    have sq := Nat.pow_le_pow_left bad 2
    have up := Nat.mul_le_mul_left 65536 (hs.trans ht)
    have loss : u*u≤(131072*m)*u := by nlinarith only [sq,up]
    have lo := Nat.le_of_mul_le_mul_right loss (show 0<u by omega)
    omega
  simpa only [depth,Nat.log_pow (by decide : 1<2)] using he

/-- One sufficiently large logarithmic block with the indicated true-density
drop produces a uniformly good window length X=2^(t+u). -/
theorem near_linear_step {m u t K h : ℕ} (hm : 2≤m) (hu : 1048576*(m+1)≤u)
    (ht : m*u≤t) (ht' : t≤2*m*u) (hK : 32*K≤2^h) (hKu : 6*K≤2^u)
    (drop : densityBits 3 (2^t)+h≤densityBits 3 (2^(t+u))) (a : ℕ) :
    K*(badWindow (2^(t-u)) a (2^(t+u))).card≤2^(t+u) := by
  let L := 2^t
  let X := 2^(t+u)
  have hp : 0<L := by dsimp [L]; positivity
  have hpos : 0<u := by omega
  have htl : u≤t := (Nat.le_mul_of_pos_left _ (by omega : 0<m)).trans ht
  have htbig : 3≤t := by omega
  have hl : 6≤L := (show 6≤(2:ℕ)^3 by decide).trans (Nat.pow_le_pow_right (by decide) htbig)
  have e : X=L*2^u := pow_add _ _ _
  have x2 : 2≤2^u := (show (2:ℕ)=2^1 by decide) ▸ Nat.pow_le_pow_right (by decide) hpos
  have fit : 2*L≤X := by rw [e]; nlinarith only [Nat.mul_le_mul_left L x2]
  have rd (n : ℕ) : extrem 3 (2*n)≤2*extrem 3 n := by
    simp only [extrem,Erdos142Ambient.official_r3_eq]
    simpa [two_mul] using rothNumberNat_add_le n n
  have hh := coarse_roth_lower hp
  have cap := hh.trans (Nat.mul_le_mul_left _ (rd L))
  have hc := block_behrend (m:=m) (by omega) hu ht'
  have he : 2^(t-u)*2^(128*depth L+2)≤L := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by change 128*depth L+4≤u at hc; omega)
  have g : 2*2^(t-u)≤extrem 3 L := by
    apply Nat.le_of_mul_le_mul_left (c:=2^(128*depth L+1)) _ (by positivity)
    rw [pow_succ (2:ℕ) (128*depth L+1),pow_succ (2:ℕ) (128*depth L)] at he
    rw [pow_succ (2:ℕ) (128*depth L)]
    nlinarith only [he,cap]
  have saving := roth_scale_saving drop
  change 2^h*L*extrem 3 X≤2*X*extrem 3 L at saving
  have hmult := Nat.mul_le_mul_right (L*extrem 3 X) hK
  have hdouble := Nat.mul_le_mul_left (8*K*L) (rd X)
  have cost : 8*K*L*extrem 3 (2*X)≤X*extrem 3 L := by nlinarith only [saving,hmult,hdouble]
  have width : 2*K*(2*L+1)≤X := by
    rw [e]; have hu' := Nat.mul_le_mul_left L hKu
    have hsm := Nat.le_mul_of_pos_right K hp
    nlinarith only [hu',hsm]
  exact dense_gap_window hl g cost width fit a

/-- On a sequence of scales X→∞ the additive gap has almost full power
of X, uniformly away from a vanishing proportion of lengths. The stated
Roth upper estimate follows e.g. from Kelley–Meka or Bloom–Sisask. -/
theorem near_linear_windows (thin : RothThin) (p K H : ℕ) :
    ∃ X≥H, ∃ G : ℕ, X^(p-1)≤G^p ∧ ∀ a : ℕ, K*(badWindow G a X).card≤X := by
  let m := 2*p+2
  let h := 32*K
  let J := 1048576*(m+1)+6*K+H
  have hm : 2≤m := by dsimp [m]; omega
  obtain ⟨j,hj,i,hi,hd⟩ := telescoping_drop (fun t => densityBits 3 (2^t)) (m:=m) (by omega)
    (fun c => roth_bits_growth thin (by omega) c) h J
  let u := 2^j
  let t := (m+i)*u
  have uj : j≤u := (Nat.lt_two_pow_self (n:=j)).le
  have hu : 1048576*(m+1)≤u := by dsimp [J] at hj; omega
  have ht : m*u≤t := Nat.mul_le_mul_right u (by omega)
  have ht' : t≤2*m*u := Nat.mul_le_mul_right u (by omega)
  have ul : u≤t := (Nat.le_mul_of_pos_left u (by omega : 0<m)).trans ht
  have hK : 32*K≤2^h := (Nat.lt_two_pow_self (n:=h)).le
  have hKu : 6*K≤2^u := by
    have le := (Nat.lt_two_pow_self (n:=u)).le; dsimp [J] at hj; omega
  have drop : densityBits 3 (2^t)+h≤densityBits 3 (2^(t+u)) := by
    simpa only [t,u,Nat.add_mul,one_mul] using hd
  refine ⟨2^(t+u),?_,2^(t-u),?_,near_linear_step hm hu ht ht' hK hKu drop⟩
  · have le := (Nat.lt_two_pow_self (n:=t+u)).le; dsimp [J] at hj; omega
  · rw [←pow_mul,←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    cases p with
    | zero => simp
    | succ p =>
      have de : t-u+u=t := Nat.sub_add_cancel ul
      change (2*(p+1)+2)*u≤t at ht
      have mul := congrArg (·*(p+1)) de
      simp only [Nat.add_sub_cancel]
      nlinarith only [ht,mul,de,Nat.zero_le u]

end LTS142.Gap
