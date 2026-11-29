import GridQuadrature
import ChartDeficit
namespace LTS142.Charts
open Finset Erdos142Fourier LTS142.Gap
variable {q : ℕ} [NeZero q] (χ : Character q)
noncomputable def rotation (angle : ℝ) (x : ℕ) := Complex.exp (Complex.I*((angle*(x:ℝ):ℝ):ℂ))
noncomputable def mixedPhase (a : ZMod q) (r : ℝ) (x : ℕ) := χ.val (a*(x:ZMod q))*rotation r x

theorem rot_add (r : ℝ) (x y : ℕ) : rotation r (x+y)=rotation r x*rotation r y := by
  unfold rotation; rw [←Complex.exp_add]; push_cast; congr 1; ring
theorem rot_unit (r : ℝ) (x : ℕ) : ‖rotation r x‖=1 := by
  unfold rotation; rw [mul_comm,Complex.norm_exp_ofReal_mul_I]

theorem rot_near (r : ℝ) (x : ℕ) (small : |r| *x≤1) : ‖rotation r x-1‖≤2*|r| *x := by
  have norm : ‖Complex.I*((r*x:ℝ):ℂ)‖=|r| *x := by
    simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  have le := Complex.norm_exp_sub_one_le (norm.le.trans small)
  change ‖rotation r x-1‖≤2*‖Complex.I*((r*x:ℝ):ℂ)‖ at le
  rw [norm] at le; linarith only [le,show 2*(|r| *x)=2*|r| *x by ring]

theorem range_orth {a : ZMod q} (ne : a≠0) :
    (∑ j∈range q, χ.val (a*((j:ZMod q)+1)))=0 := by
  let E : Fin q ≃ ZMod q := {
    toFun := fun j => (j.val:ZMod q)
    invFun := fun x => ⟨x.val,ZMod.val_lt x⟩
    left_inv := by intro j; apply Fin.ext; simp [ZMod.val_natCast,Nat.mod_eq_of_lt j.isLt]
    right_inv := fun x => ZMod.natCast_zmod_val x }
  have h := E.sum_comp (fun x => χ.val (a*x))
  have he : (∑ j∈range q, χ.val (a*(j:ZMod q)))=∑ x, χ.val (a*x) := by
    rw [←h,Finset.sum_fin_eq_sum_range]
    apply sum_congr rfl; intro j hj; simp [E,mem_range.mp hj]
  simp only [mul_add,mul_one,χ.add,←sum_mul,he,χ.orth,if_neg ne,zero_mul]

theorem cell_phase_difference {M : ℕ} (a : ZMod q) (r : ℝ) (small : |r| *(q*M:ℕ)≤1)
    (i j u : ℕ) (hj : j<q) (ur : u<M) :
    ‖mixedPhase χ a r (loc i j u q M)-χ.val (a*((j:ZMod q)+1))*rotation r (i*(q*M))‖≤2*|r| *(q*M:ℕ) := by
  let l := q*u+j+1
  have fit : l≤q*M := by
    have m := Nat.mul_le_mul_left q (show u+1≤M by omega); rw [Nat.mul_add,Nat.mul_one] at m; dsimp [l]; omega
  have le : (l:ℝ)≤(q*M:ℕ) := by exact_mod_cast fit
  have part := mul_le_mul_of_nonneg_left le (abs_nonneg r)
  have split : loc i j u q M=i*(q*M)+l := by dsimp [loc,l]; ring
  have red : ((loc i j u q M:ℕ):ZMod q)=(j:ZMod q)+1 := by simp [loc]
  rw [mixedPhase,red,split,rot_add]
  change ‖_ - χ.val (a*((j:ZMod q)+1))*rotation r (i*(q*M))‖≤_
  rw [show χ.val (a*((j:ZMod q)+1))*(rotation r (i*(q*M))*rotation r l)-
    χ.val (a*((j:ZMod q)+1))*rotation r (i*(q*M))=
    (χ.val (a*((j:ZMod q)+1))*rotation r (i*(q*M)))*(rotation r l-1) by ring]
  simp only [norm_mul,χ.norm_one,rot_unit,one_mul]
  exact (rot_near r l (part.trans small)).trans (mul_le_mul_of_nonneg_left le (by positivity))

theorem major_arc_sum {k b M : ℕ} (hk : 2≤k) {a : ZMod q} (ne : a≠0) (r : ℝ)
    {A : Finset ℕ} (sub : A⊆Icc 1 (b*q*M)) (free : (A:Set ℕ).IsAPOfLengthFree k)
    (small : |r| *(q*M:ℕ)≤1) :
    ‖∑ x∈A, mixedPhase χ a r x‖≤A.card*(2*|r| *(q*M:ℕ))+((b*q*extrem k M:ℕ):ℝ)-A.card := by
  let z (i j : ℕ) := χ.val (a*((j:ZMod q)+1))*rotation r (i*(q*M))
  have good (i j : ℕ) : ‖z i j‖≤1 := by simp [z,χ.norm_one,rot_unit]
  have zero (i : ℕ) : (∑ j∈range q, z i j)=0 := by simp only [z,←sum_mul,range_orth χ ne,zero_mul]
  have near (i : ℕ) (_ : i<b) (j : ℕ) (hj : j<q) (u : ℕ) (hu : u∈cell A q M i j) :
      ‖mixedPhase χ a r (loc i j u q M)-z i j‖≤2*|r| *(q*M:ℕ) :=
    cell_phase_difference χ a r small i j u hj ((cell_mem _ _ _ _ _ _).mp hu).1
  have h := grid_error hk (NeZero.pos q) sub free (mixedPhase χ a r) z (fun i _ j _ => good i j) near
  simpa only [zero,sum_const_zero,mul_zero,sub_zero] using h
end LTS142.Charts
