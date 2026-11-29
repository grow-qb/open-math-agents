import RationalArcCriterion
import SpectralModel
import IntervalWindow
namespace LTS142.Charts
open Finset Erdos142Direct Erdos142Window Erdos142Fourier LTS142.Gap
variable {p : ℕ} [NeZero p]

theorem lift_weight_sum (A : Finset ℕ) (fit : ∀ x∈A, x<p) (f : ZMod p → ℂ) :
    (∑ x : ZMod p, ((ind (liftSet p A) x:ℝ):ℂ)*f x)=∑ n∈A, f (n:ZMod p) := by
  classical
  have eq : A.image (fun n : ℕ => (n:ZMod p))=liftSet p A := by
    ext x; constructor
    · intro hx; obtain ⟨n,hn,rfl⟩:=mem_image.mp hx
      simpa only [mem_lift,ZMod.val_natCast_of_lt (fit n hn)] using hn
    · intro hx; exact mem_image.mpr ⟨x.val,(mem_lift ..).mp hx,ZMod.natCast_zmod_val x⟩
  have inj : Set.InjOn (fun n : ℕ => (n:ZMod p)) A := by
    intro a ha b hb equal; simpa only [ZMod.val_natCast_of_lt (fit _ ha),ZMod.val_natCast_of_lt (fit _ hb)] using congrArg ZMod.val equal
  calc
    _ = ∑ x∈liftSet p A, f x := by classical simp [ind,ite_mul,apply_ite,liftSet,sum_filter]
    _ = _ := by rw [←eq,sum_image inj]

theorem cyclic_arc_norm {A : Finset ℕ} {X : ℕ} (fit : X<p) (sub : A⊆Icc 1 X) (j : ZMod p) :
    (p:ℝ)*‖balancedCoeff (standardCharacter p) (liftSet p A) (interval p X) ((A.card:ℝ)/X) j‖=
      angularError (2*Real.pi*((-j).val:ℝ)/p) A X := by
  classical
  let c : ℝ := (A.card:ℝ)/X
  let χ := standardCharacter p
  let F := fun x : ZMod p => χ.val (-(j*x))
  have test (n : ℕ) : F (n:ZMod p)=rotation (2*Real.pi*((-j).val:ℝ)/p) n := by
    have he := rational_phase (q:=p) (-j).val 0 n
    simpa [F,χ,mixedPhase,rotation,neg_mul] using he
  have emp := lift_weight_sum A (fun n hn => (mem_Icc.mp (sub hn)).2.trans_lt fit) F
  have box := lift_weight_sum (Icc 1 X) (fun n hn => (mem_Icc.mp hn).2.trans_lt fit) F
  simp_rw [test] at emp box
  have expand : balancedCoeff χ (liftSet p A) (interval p X) c j=
      (p:ℂ)⁻¹*((∑ n∈A,rotation (2*Real.pi*((-j).val:ℝ)/p) n)-
      (c:ℂ)*(∑ n∈Icc 1 X,rotation (2*Real.pi*((-j).val:ℝ)/p) n)) := by
    unfold balancedCoeff hat interval
    rw [←emp,←box]
    congr 1; rw [Finset.mul_sum,←Finset.sum_sub_distrib]; apply sum_congr rfl; intro x hx; dsimp [F]; push_cast; ring
  change (p:ℝ)*‖balancedCoeff χ _ _ c j‖=_
  rw [expand,norm_mul,norm_inv,Complex.norm_natCast,←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast NeZero.ne p),one_mul]
  simp [angularError,c]

theorem cyclic_uniform_test {A : Finset ℕ} {H W P X k : ℕ} (fit : X<p) (sub : A⊆Icc 1 X)
    (free : (A:Set ℕ).IsAPOfLengthFree k) (top : A.card=extrem k X) (hk : k∈({3,4}:Finset ℕ))
    (good : uniformLength H W P X) (j : ZMod p) (d u : ℕ) (hd : 0<d) (dh : d≤H)
    (near : |2*Real.pi*((-j).val:ℝ)/p-2*Real.pi*u/d| *X≤W) :
    (P:ℝ)*p*‖balancedCoeff (standardCharacter p) (liftSet p A) (interval p X) ((A.card:ℝ)/X) j‖≤6*A.card := by
  let r := 2*Real.pi*((-j).val:ℝ)/p-2*Real.pi*u/d
  have h := good k hk A sub free top d hd dh u r near
  rw [mul_assoc,cyclic_arc_norm fit sub]
  simpa [r] using h
end LTS142.Charts
