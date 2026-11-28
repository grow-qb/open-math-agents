import ThreeLayerAlphabet
import ThreeLayerEnergy
import RadixSeparation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace LTS142.ThreeLayer
open Finset

theorem encoded_curvature {R : ℕ} (hR : 0<R) (s t u : Symbol R)
    (ha : (encode s).1+(encode u).1=2*(encode t).1)
    (hb : (encode s).2+(encode u).2=2*(encode t).2) :
    ((tNat s:ℤ)-tNat u)^2+(zLift s-zLift u)^2≤
      4*(energy (tNat s) (zLift s)+energy (tNat u) (zLift u)-2*energy (tNat t) (zLift t)) := by
  have h₁ : (((tNat s:ℤ)-2*tNat t+tNat u:ℤ):ZMod (6144*R))=0 := by
    push_cast; change (encode s).1-2*(encode t).1+(encode u).1=0; rw [← ha]; ring
  have h₂ : ((vLift s-2*vLift t+vLift u:ℤ):ZMod (6144*R))=0 := by
    push_cast; change (encode s).2-2*(encode t).2+(encode u).2=0; rw [← hb]; ring
  obtain ⟨i,hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h₁
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h₂
  push_cast at hi hj
  apply triple_energy (by positivity) (symbol_cell hR s) (symbol_cell hR t) (symbol_cell hR u) hi (j:=j)
  nlinarith only [lift_identity s,lift_identity t,lift_identity u,hj]

def total {R n : ℕ} (s : Fin n → Symbol R) : ℤ := ∑ i, energy (tNat (s i)) (zLift (s i))

def shift {R n : ℕ} (B x : ℕ) (s : Fin n → Symbol R) (i : Fin n) :
    ZMod (6144*R) × ZMod (6144*R) :=
  ((encode (s i)).1-(B:ZMod (6144*R))^i.val*x,
   (encode (s i)).2-(B:ZMod (6144*R))^(n+i.val)*x)

theorem shift_injective {R n : ℕ} (hR : 0<R) (B x : ℕ) :
    Function.Injective (fun s : Fin n → Symbol R => shift B x s) := by
  intro s t hs
  funext i
  apply encode_injective hR
  exact Prod.ext (sub_left_inj.mp (congrArg Prod.fst (congrFun hs i)))
    (sub_left_inj.mp (congrArg Prod.snd (congrFun hs i)))

theorem aligned_energy {R n B U : ℕ} (hR : 0<R) (hB : 0<B)
    (hscale : B*U=6144*R) (hp : B^(n+n)=6144*R)
    (x d : ℕ) (hd : 0<d) (hdp : 8*d<6144*R)
    (s t u : Fin n → Symbol R) (T : Fin n → ZMod (6144*R) × ZMod (6144*R))
    (hs : shift B x s=T) (ht : shift B (x+d) t=T) (hu : shift B (x+2*d) u=T) :
    (U:ℤ)^2≤64*(total s+total u-2*total t) := by
  have first (a : Fin n → Symbol R) (y : ℕ) (h : shift B y a=T) (i : Fin n) :
      (encode (a i)).1=(T i).1+(B:ZMod (6144*R))^i.val*y :=
    sub_eq_iff_eq_add.mp (congrArg Prod.fst (congrFun h i))
  have second (a : Fin n → Symbol R) (y : ℕ) (h : shift B y a=T) (i : Fin n) :
      (encode (a i)).2=(T i).2+(B:ZMod (6144*R))^(n+i.val)*y :=
    sub_eq_iff_eq_add.mp (congrArg Prod.snd (congrFun h i))
  have h₁ (i : Fin n) : (encode (s i)).1+(encode (u i)).1=2*(encode (t i)).1 := by
    rw [first _ _ hs,first _ _ hu,first _ _ ht]; push_cast; ring
  have h₂ (i : Fin n) : (encode (s i)).2+(encode (u i)).2=2*(encode (t i)).2 := by
    rw [second _ _ hs,second _ _ hu,second _ _ ht]; push_cast; ring
  let Tdiff (i : Fin n) : ℤ := 4*((tNat (u i):ℤ)-tNat (s i))
  let Zdiff (i : Fin n) : ℤ := zLift (u i)-zLift (s i)
  let lift : Fin (n+n) → ℤ := Fin.addCases Tdiff Zdiff
  have hl (i : Fin (n+n)) : ((lift i:ℤ):ZMod (6144*R))=(B:ZMod (6144*R))^i.val*(8*d:ℕ) := by
    induction i using Fin.addCases with
    | left k =>
      simp only [lift,Fin.addCases_left,Tdiff,Fin.val_castAdd]
      push_cast
      change 4*((encode (u k)).1-(encode (s k)).1)=_
      rw [first _ _ hu,first _ _ hs]; push_cast; ring
    | right k =>
      simp only [lift,Fin.addCases_right,Zdiff,Fin.val_natAdd]
      have co (a : Symbol R) : ((zLift a:ℤ):ZMod (6144*R))=4*(encode a).2 := by
        have hh := congrArg (fun z:ℤ => (z:ZMod (6144*R))) (lift_identity a)
        push_cast at hh
        have hz : (6144:ZMod (6144*R))*R=0 := by
          rw [← Nat.cast_ofNat (R:=ZMod (6144*R)) (n:=6144),← Nat.cast_mul,ZMod.natCast_self]
        simpa [encode,hz] using hh
      rw [Int.cast_sub,co,co,second _ _ hu,second _ _ hs]; push_cast; ring
  have hnz : ((8*d:ℕ):ZMod (6144*R))≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun hh => (Nat.le_of_dvd (by positivity) hh).not_gt hdp
  obtain ⟨i,hi⟩ := LTS142.TwoArc.radix_separation hB hscale hp hnz lift hl
  let gap (j : Fin n) : ℤ := ((tNat (s j):ℤ)-tNat (u j))^2+(zLift (s j)-zLift (u j))^2
  have hgap (j : Fin n) : 0≤gap j := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hone (j : Fin n) : gap j≤∑ k, gap k :=
    single_le_sum (f:=gap) (fun z _ => hgap z) (mem_univ j)
  have hlarge : (U:ℤ)^2≤16*∑ k, gap k := by
    induction i using Fin.addCases with
    | left k =>
      simp only [lift,Fin.addCases_left,Tdiff] at hi
      have := hone k
      dsimp only [gap] at this
      nlinarith only [hi,this,sq_nonneg (zLift (s k)-zLift (u k))]
    | right k =>
      simp only [lift,Fin.addCases_right,Zdiff] at hi
      have hh := hone k
      change ((tNat (s k):ℤ)-tNat (u k))^2+(zLift (s k)-zLift (u k))^2≤∑ j, gap j at hh
      nlinarith only [hi,hh,sq_nonneg ((tNat (s k):ℤ)-tNat (u k)),sq_nonneg (zLift (s k)-zLift (u k))]
  have hsum := sum_le_sum (s:=univ) fun j _ => encoded_curvature hR (s j) (t j) (u j) (h₁ j) (h₂ j)
  change (∑ j, gap j)≤_ at hsum
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib] at hsum
  unfold total
  linarith only [hsum,hlarge]

end LTS142.ThreeLayer
