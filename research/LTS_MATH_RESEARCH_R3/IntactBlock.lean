import MidpointBarrier

namespace LTS142.Rulers
open Finset

/-- If every interior center of an entire block has a short symmetric
pair in S, its contribution to the total Bellman lifetime is at least m³. -/
theorem block_lifetime {B m l : ℕ} (hB : 0<B) (hm : 0<m) (S : Finset ℕ) (U : ℕ → ℝ)
    (hU : admissible S U)
    (hcover : ∀ x : ℕ, l+B≤x → x+B≤l+8*(B*m) →
      ∃ d : ℕ, 0<d ∧ d<B ∧ x-d∈S ∧ x+d∈S) :
    (m:ℝ)^3≤∑ x∈S ∩ Icc l (l+8*(B*m)), U x := by
  classical
  let w := B*m
  let r := l+8*w
  have hw : B≤w := by dsimp [w]; exact Nat.le_mul_of_pos_right _ hm
  let tgt (i : Fin m) := l+4*w+B*i.val
  have bounds (i : Fin m) : l+4*w≤tgt i ∧ tgt i≤l+5*w := by
    have hc := Nat.mul_le_mul_left B i.isLt.le
    dsimp [tgt,w] at *
    omega
  have pick (i : Fin m) : ∃ d : ℕ, 0<d ∧ d<B ∧ tgt i-d∈S ∧ tgt i+d∈S := by
    have ht := bounds i
    exact hcover _ (by omega) (by change tgt i+B≤l+8*w; omega)
  choose d hd hsmall hmem _ using pick
  let y (i : Fin m) := tgt i-d i
  have hy (i : Fin m) : l+3*w≤y i ∧ y i≤l+5*w := by
    have hb := bounds i
    have hs := hsmall i
    dsimp only [y]; omega
  have inj : Function.Injective y := by
    intro i j he
    by_contra hn
    have hne : i.val≠j.val := fun h => hn (Fin.ext h)
    have hcmp (a b : Fin m) (hlt : a.val<b.val) : y a<y b := by
      have hbetween := Nat.mul_le_mul_left B (show a.val+1≤b.val from hlt)
      have hs := hsmall b
      dsimp [y,tgt]
      rw [Nat.mul_add,Nat.mul_one] at hbetween
      omega
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact (hcmp i j hl).ne he
    · exact (hcmp j i hl).ne he.symm
  have per (i : Fin m) : (m:ℝ)^2≤U (y i) := by
    have hyy := hy i
    have hI : y i∈Icc l r := mem_Icc.mpr ⟨by omega,by dsimp [r]; omega⟩
    have hh := midpoint_barrier (B:=B) S U hU (l:=l) (r:=r)
      (fun x _ hl hr => hcover x hl.le hr.le) (hmem i) hI
    have hlow : (3:ℝ)*w≤(y i:ℝ)-l := by
      have h : (l:ℝ)+3*w≤y i := by exact_mod_cast hyy.1
      linarith only [h]
    have hhigh : (3:ℝ)*w≤(r:ℝ)-y i := by
      have h : (y i:ℝ)≤l+5*(w:ℝ) := by exact_mod_cast hyy.2
      dsimp [r]; push_cast; linarith only [h]
    have hprod := mul_le_mul hlow hhigh (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) w] : 0≤(y i:ℝ)-l)
    have hpow : (m:ℝ)≤(m:ℝ)^2 := by
      have h : (1:ℝ)≤m := by exact_mod_cast hm
      nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) m)]
    have hs := mul_le_mul_of_nonneg_left hpow (sq_nonneg (B:ℝ))
    have hcut : (r:ℝ)-l=8*((B:ℝ)*m) := by simp [r,w]
    change ((y i:ℝ)-l)*((r:ℝ)-y i)-(B:ℝ)*((r:ℝ)-l)≤(B:ℝ)^2*U (y i) at hh
    rw [hcut] at hh
    change (3*(↑(B*m):ℝ))*(3*(↑(B*m):ℝ))≤_ at hprod
    push_cast at hprod
    have hfin : (B:ℝ)^2*(m:ℝ)^2≤(B:ℝ)^2*U (y i) := by nlinarith only [hh,hprod,hs]
    exact (le_of_mul_le_mul_left hfin (by exact_mod_cast (show 0<B^2 by positivity)))
  let E := S ∩ Icc l r
  have hsub : univ.image y⊆E := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    have hy' := hy i
    exact mem_inter.mpr ⟨hmem i,mem_Icc.mpr ⟨by omega,by dsimp [r]; omega⟩⟩
  have hsum := sum_le_sum_of_subset_of_nonneg (f:=U) hsub (fun x hx _ => hU.1 _ (mem_inter.mp hx).1)
  rw [sum_image (f:=U) (g:=y) (fun a _ b _ h => inj h)] at hsum
  calc
    (m:ℝ)^3 = ∑ _i : Fin m, (m:ℝ)^2 := by simp; ring
    _ ≤ ∑ i : Fin m, U (y i) := sum_le_sum fun i _ => per i
    _ ≤ _ := hsum

end LTS142.Rulers
