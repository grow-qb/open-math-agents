import GridLabel
import RothConsequence
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! A direct integer specialization of the doubled-palette extraction
argument in npnelson's team note #194980. The explicit finite grid
removes the free rotation parameter. -/
namespace Erdos142Ambient
open Finset Erdos142Window

theorem doubled_palette_rigid {N Q B x y z i j k : ℕ} (hm : x+z=2*y)
    (hi : i∈Icc 1 (Q*B)) (hj : j∈Icc 1 (Q*B)) (hk : k∈Icc 1 (Q*B))
    (t : ZMod (4*(Q*B))) (hx : gridLabel N Q B x+t=2*i)
    (hy : gridLabel N Q B y+t=2*j) (hz : gridLabel N Q B z+t=2*k) : i+k=j+j := by
  let E : ℤ := (gridCode N B x:ℤ)+gridCode N B z-2*gridCode N B y
  let F : ℤ := (i:ℤ)+k-2*j
  have hcast : ((E-2*F:ℤ):ZMod (4*(Q*B)))=0 := by
    dsimp [E,F]; push_cast
    change gridLabel N Q B x+gridLabel N Q B z-2*gridLabel N Q B y-
      2*((i:ZMod (4*(Q*B)))+k-2*j)=0
    linear_combination hx+hz-2*hy
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  let m := Q*B
  change E-2*F=((4*m:ℕ):ℤ)*u at hu
  rw [Nat.cast_mul,Nat.cast_ofNat] at hu
  have he : |E|≤1 := cell_midpoint hm N B
  have hev : E=2*(F+2*(m:ℤ)*u) := by linarith only [hu]
  have ⟨h₁,h₂⟩ := abs_le.mp he
  have hzero : E=0 := by omega
  have hd : 2*(m:ℤ)∣F := ⟨-u,by nlinarith only [hu,hzero]⟩
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
  change i≤m at hi₂
  change j≤m at hj₂
  change k≤m at hk₂
  have hf := Int.eq_zero_of_abs_lt_dvd hd (show |F|<2*(m:ℤ) by dsimp [F]; exact abs_lt.mpr ⟨by omega,by omega⟩)
  dsimp [F] at hf
  omega

theorem grid_extract {A : Finset ℕ} {N Q B : ℕ} (hA : A⊆Icc 1 N)
    (hQ : 0<Q) (hB : 0<B) (hclean : shortPairs A Q B N=∅) :
    ∃ U⊆A, ThreeAPFree (U:Set ℕ) ∧ A.card*rothNumberNat (Q*B)≤4*(Q*B)*U.card := by
  classical
  let m := Q*B
  have hm : 0<m := Nat.mul_pos hQ hB
  let : NeZero (4*(Q*B)) := ⟨by positivity⟩
  obtain ⟨P,hP,hc,hfree⟩ := interval_extremizer m
  let f : ℕ → ZMod (4*(Q*B)) := fun i => 2*i
  let C := P.image f
  have hinj : Set.InjOn f P := by
    intro i hi j hj he
    have hib := (mem_Icc.mp (hP hi)).2
    have hjb := (mem_Icc.mp (hP hj)).2
    have hi' : 2*i<4*(Q*B) := by change i≤Q*B at hib; omega
    have hj' : 2*j<4*(Q*B) := by change j≤Q*B at hjb; omega
    have he' : ((2*i:ℕ):ZMod (4*(Q*B)))=((2*j:ℕ):ZMod (4*(Q*B))) := by simpa [f] using he
    have hh := congrArg ZMod.val he'
    rw [ZMod.val_natCast_of_lt hi',ZMod.val_natCast_of_lt hj'] at hh
    omega
  let U := fun t : ZMod (4*(Q*B)) => A.filter fun x => gridLabel N Q B x+t∈C
  obtain ⟨t,_,hmax⟩ := exists_max_image univ (fun t => (U t).card) univ_nonempty
  have hs (x : ℕ) : (∑ s : ZMod (4*(Q*B)), if gridLabel N Q B x+s∈C then 1 else 0) = C.card := by
    calc
      _ = ∑ s : ZMod (4*(Q*B)), (if s∈C then 1 else 0) :=
        Equiv.sum_comp (Equiv.addLeft _) (fun s => if s∈C then 1 else 0)
      _ = _ := by simp
  have hsum : (∑ s, (U s).card)=A.card*C.card := by
    unfold U
    simp only [card_filter]
    rw [sum_comm]
    simp [hs]
  have hcount := sum_le_sum (s:=univ) hmax
  rw [hsum,show C.card=P.card from card_image_of_injOn hinj,hc] at hcount
  have hsub : U t⊆A := filter_subset _ _
  refine ⟨U t,hsub,?_,by simpa [ZMod.card,m] using hcount⟩
  intro x hx y hy z hz hmid
  obtain ⟨i,hi,hi'⟩ := mem_image.mp (mem_filter.mp hx).2
  obtain ⟨j,hj,hj'⟩ := mem_image.mp (mem_filter.mp hy).2
  obtain ⟨k,hk,hk'⟩ := mem_image.mp (mem_filter.mp hz).2
  have hm' : x+z=2*y := by omega
  have hij := hfree hi hj hk (doubled_palette_rigid hm' (hP hi) (hP hj) (hP hk) t hi'.symm hj'.symm hk'.symm)
  have hl : gridLabel N Q B x=gridLabel N Q B y := add_right_cancel (hi'.symm.trans (hij ▸ hj'))
  have hkj : k=j := by
    have hh := doubled_palette_rigid hm' (hP hi) (hP hj) (hP hk) t hi'.symm hj'.symm hk'.symm
    omega
  have hl' : gridLabel N Q B z=gridLabel N Q B y := add_right_cancel (hk'.symm.trans (hkj ▸ hj'))
  have bad (u d : ℕ) (hd : 0<d) (hx : u∈A) (hy : u+d∈A) (hz : u+2*d∈A)
      (he : gridLabel N Q B u=gridLabel N Q B (u+d)) : False := by
    obtain ⟨hq,hcost⟩ := same_label_step hQ hB (mem_Icc.mp (hA hy)).2 he
    have hh : (u,u+d)∈shortPairs A Q B N := by
      apply mem_filter.mpr
      have hdiff : ((u+d:ℕ):ℤ)-u=d := by omega
      refine ⟨mem_product.mpr ⟨hx,hy⟩,by dsimp; omega,?_,?_,u+2*d,hz,?_⟩
      · rw [hdiff]; exact_mod_cast hq
      · simpa only [hdiff,Int.natAbs_natCast] using hcost
      · dsimp; omega
    rw [hclean] at hh
    exact notMem_empty _ hh
  by_contra he
  rcases lt_or_gt_of_ne he with h|h
  · exact bad x (y-x) (by omega) (hsub hx)
      (by rw [show x+(y-x)=y by omega]; exact hsub hy)
      (by rw [show x+2*(y-x)=z by omega]; exact hsub hz)
      (by rw [show x+(y-x)=y by omega]; exact hl)
  · exact bad z (y-z) (by omega) (hsub hz)
      (by rw [show z+(y-z)=y by omega]; exact hsub hy)
      (by rw [show z+2*(y-z)=x by omega]; exact hsub hx)
      (by rw [show z+(y-z)=y by omega]; exact hl')

end Erdos142Ambient
