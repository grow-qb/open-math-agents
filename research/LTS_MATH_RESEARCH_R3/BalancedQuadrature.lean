import GridQuadrature
namespace LTS142.Charts
open Finset LTS142.Gap
variable {b q M : ℕ}

theorem centered_table {k : ℕ} (hk : 2≤k) (hq : 0<q) (size : 0<b*q*M)
    {A : Finset ℕ} (sub : A⊆Icc 1 (b*q*M)) (free : (A:Set ℕ).IsAPOfLengthFree k)
    (f : ℕ → ℂ) (z : ℕ → ℕ → ℂ) {ε : ℝ} (bounded : ∀ i<b, ∀ r<q, ‖z i r‖≤1)
    (test : ∀ i<b, ∀ r<q, ∀ u<M, ‖f (loc i r u q M)-z i r‖≤ε) :
    ‖(∑ x∈A,f x)-((A.card:ℂ)/(b*q*M:ℕ))*(∑ x∈Icc 1 (b*q*M),f x)‖≤
      2*A.card*ε+2*(((b*q*extrem k M:ℕ):ℝ)-A.card) := by
  let R := extrem k M
  let X := b*q*M
  let F := ∑ x∈A,f x
  let U := ∑ x∈Icc 1 X,f x
  let Z := ∑ i∈range b, ∑ r∈range q, z i r
  let a : ℝ := A.card
  let n : ℝ := X
  let w := a/n
  let D : ℝ := (b*q:ℕ)*R-a
  have npos : 0<n := by dsimp [n,X]; exact_mod_cast size
  have wpos : 0≤w := div_nonneg (Nat.cast_nonneg _) npos.le
  have wn : w*n=a := div_mul_cancel₀ _ npos.ne'
  have near := grid_error hk hq sub free f z bounded (fun i hi r hr u hu => test i hi r hr u ((cell_mem _ _ _ _ _ _).mp hu).1)
  change ‖F-(R:ℂ)*Z‖≤a*ε+((b*q*R:ℕ):ℝ)-a at near
  have hit : ‖F-(R:ℂ)*Z‖≤a*ε+D := by dsimp [D]; push_cast at near ⊢; linarith only [near]
  have whole := table_error (R:=M) (A:=Icc 1 X) (b:=b) (q:=q) (M:=M) (by rfl)
    (fun i r => (card_le_card (show cell (Icc 1 X) q M i r⊆range M from filter_subset _ _)).trans_eq (card_range M))
    f z bounded (fun i hi r hr u hu => test i hi r hr u ((cell_mem _ _ _ _ _ _).mp hu).1)
  have int : (Icc 1 X).card=X := by simp
  rw [int] at whole
  change ‖U-(M:ℂ)*Z‖≤n*ε+n-n at whole
  rw [add_sub_cancel_right] at whole
  have zcap : ‖Z‖≤(b*q:ℕ) := by
    apply (norm_sum_le _ _).trans
    have le := sum_le_sum (s:=range b) (fun i hi => (norm_sum_le _ _).trans (sum_le_sum (s:=range q)
      (fun r hr => bounded i (mem_range.mp hi) r (mem_range.mp hr))))
    exact le.trans_eq (by simp)
  have hcount := count_partition sub
  have cap := sum_le_sum (s:=range b) (fun i _ => sum_le_sum (s:=range q) (fun r _ => band_cap (M:=M) hk hq free (i*(q*M)+r)))
  change (∑ i∈range b,∑ r∈range q,(cell A q M i r).card)≤_ at cap
  rw [hcount] at cap; simp at cap
  have Dpos : 0≤D := by dsimp [D,a,R]; exact sub_nonneg.mpr (by exact_mod_cast (by simpa [mul_assoc] using cap : A.card≤b*q*extrem k M))
  have den : n=(b*q:ℕ)*(M:ℝ) := by dsimp [n,X]; push_cast; ring
  have ncell : 0<((b*q:ℕ):ℝ) := by exact_mod_cast (Nat.pos_of_mul_pos_right size)
  have coeff : (R-w*M)*((b*q:ℕ):ℝ)=D := by
    dsimp [D]; rw [den] at wn; nlinarith only [wn]
  have cpos : 0≤(R:ℝ)-w*M := nonneg_of_mul_nonneg_left (coeff ▸ Dpos) ncell
  have mid : ‖(((R:ℝ)-w*M:ℝ):ℂ)*Z‖≤D := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg cpos,←coeff]
    exact mul_le_mul_of_nonneg_left zcap cpos
  have endcap := mul_le_mul_of_nonneg_left whole wpos
  rw [←mul_assoc,wn] at endcap
  have triangle := norm_add_le ((F-(R:ℂ)*Z)+(((R:ℝ)-w*M:ℝ):ℂ)*Z) ((w:ℂ)*((M:ℂ)*Z-U))
  have first := norm_add_le (F-(R:ℂ)*Z) ((((R:ℝ)-w*M:ℝ):ℂ)*Z)
  have shape : (F-(R:ℂ)*Z)+(((R:ℝ)-w*M:ℝ):ℂ)*Z+(w:ℂ)*((M:ℂ)*Z-U)=F-(w:ℂ)*U := by push_cast; ring
  rw [shape,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg wpos,norm_sub_rev ((M:ℂ)*Z) U] at triangle
  have goal : ‖F-(w:ℂ)*U‖≤2*a*ε+2*D := by linarith only [triangle,first,hit,mid,endcap]
  dsimp [F,w,a,n,X,U,D,R] at goal; push_cast at goal ⊢; linarith only [goal]
end LTS142.Charts
