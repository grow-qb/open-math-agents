import SharedGapScale

namespace LTS142.Gap
open Finset Filter LTS142.Rulers

theorem shared_step {j k : ℕ} (hj : 3≤j) (hk : 2≤k) (kj : k≤j) (jk : j≤k+1) {m u t K h : ℕ} (hm : 2≤m) (hu : 1048576*(m+1)≤u)
    (ht : m*u≤t) (ht' : t≤2*m*u) (hK : 32*K≤2^h) (hKu : 6*K≤2^u)
    (drop : densityBits j (2^t)+h≤densityBits j (2^(t+u))) (a : ℕ) :
    K*(badAt k (2^(t-u)) a (2^(t+u))).card≤2^(t+u) := by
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
  have rd (n : ℕ) (hn : 0<n) : extrem j (2*n)≤2*extrem j n := by
    simpa [two_mul] using subadditive (M:=n) (N:=n) (by omega : 2≤j) (by omega)
  have hh := coarse_roth_lower hp
  have len := length_monotone (N:=2*L) (by omega) (by decide : 2≤3) hj
  have cap := hh.trans (Nat.mul_le_mul_left _ (len.trans (rd L hp)))
  have hc := block_behrend (m:=m) (by omega) hu ht'
  have he : 2^(t-u)*2^(128*depth L+2)≤L := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by change 128*depth L+4≤u at hc; omega)
  have g : 2*2^(t-u)≤extrem j L := by
    apply Nat.le_of_mul_le_mul_left (c:=2^(128*depth L+1)) _ (by positivity)
    rw [pow_succ (2:ℕ) (128*depth L+1),pow_succ (2:ℕ) (128*depth L)] at he
    rw [pow_succ (2:ℕ) (128*depth L)]
    nlinarith only [he,cap]
  have saving := scale_saving (by omega) drop
  change 2^h*L*extrem j X≤2*X*extrem j L at saving
  have hmult := Nat.mul_le_mul_right (L*extrem j X) hK
  have hdouble := Nat.mul_le_mul_left (8*K*L) (rd X (by omega))
  have cost : 8*K*L*extrem j (2*X)≤X*extrem j L := by nlinarith only [saving,hmult,hdouble]
  have width : 2*K*(2*L+1)≤X := by
    rw [e]; have hu' := Nat.mul_le_mul_left L hKu
    have hsm := Nat.le_mul_of_pos_right K hp
    nlinarith only [hu',hsm]
  exact dense_shared hk kj jk hl g cost width fit a

theorem shared_windows  {j : ℕ} (hj : 3≤j) (thin : LengthThin j) (p K H : ℕ) :
    ∃ X≥H, ∃ G : ℕ, X^(p-1)≤G^p ∧ ∀ k : ℕ, 2≤k → k≤j → j≤k+1 → ∀ a : ℕ, K*(badAt k G a X).card≤X := by
  let m := 2*p+2
  let h := 32*K
  let J := 1048576*(m+1)+6*K+H
  have hm : 2≤m := by dsimp [m]; omega
  obtain ⟨z,hz,i,hi,hd⟩ := telescoping_drop (fun t => densityBits j (2^t)) (m:=m) (by omega)
    (fun c => bits_growth (by omega) thin (by omega) c) h J
  let u := 2^z
  let t := (m+i)*u
  have uj : z≤u := (Nat.lt_two_pow_self (n:=z)).le
  have hu : 1048576*(m+1)≤u := by dsimp [J] at hz; omega
  have ht : m*u≤t := Nat.mul_le_mul_right u (by omega)
  have ht' : t≤2*m*u := Nat.mul_le_mul_right u (by omega)
  have ul : u≤t := (Nat.le_mul_of_pos_left u (by omega : 0<m)).trans ht
  have hK : 32*K≤2^h := (Nat.lt_two_pow_self (n:=h)).le
  have hKu : 6*K≤2^u := by
    have le := (Nat.lt_two_pow_self (n:=u)).le; dsimp [J] at hz; omega
  have drop : densityBits j (2^t)+h≤densityBits j (2^(t+u)) := by
    simpa only [t,u,Nat.add_mul,one_mul] using hd
  refine ⟨2^(t+u),?_,2^(t-u),?_,fun k hk kj jk => shared_step hj hk kj jk hm hu ht ht' hK hKu drop⟩
  · have le := (Nat.lt_two_pow_self (n:=t+u)).le; dsimp [J] at hz; omega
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
