import ResidueCharts
import StandardPhase
namespace LTS142.Charts
open Finset Erdos142Fourier
variable {q b M : ℕ}
def loc (i r u : ℕ) (q M : ℕ) := i*(q*M)+q*u+r+1
def cell (A : Finset ℕ) (q M i r : ℕ) := band A q M (i*(q*M)+r)
theorem cell_mem (A : Finset ℕ) (q M i r u : ℕ) : u∈cell A q M i r ↔ u<M ∧ loc i r u q M∈A := by
  simp [cell,band,loc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem tile_sum_complex (f : ℕ → ℂ) (Q M : ℕ) :
    (∑ n∈range (Q*M), f n)=∑ i∈range M, ∑ r∈range Q, f (Q*i+r) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.mul_succ,sum_range_add,sum_range_succ,ih]

theorem weight_partition {A : Finset ℕ} (sub : A⊆Icc 1 (b*q*M)) (f : ℕ → ℂ) :
    (∑ x∈A, f x)=∑ i∈range b, ∑ r∈range q, ∑ u∈cell A q M i r, f (loc i r u q M) := by
  classical
  let g (n : ℕ) := if n+1∈A then f (n+1) else 0
  let V := (range (b*q*M)).filter (fun n => n+1∈A)
  have shape : V.image (fun n => n+1)=A := by
    ext x; constructor
    · intro h; obtain ⟨n,hn,rfl⟩:=mem_image.mp h; exact (mem_filter.mp hn).2
    · intro hx; obtain ⟨lo,hi⟩:=mem_Icc.mp (sub hx)
      exact mem_image.mpr ⟨x-1,mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel lo]⟩,Nat.sub_add_cancel lo⟩
  have total : (∑ x∈A,f x)=∑ n∈range (b*q*M), g n := by
    conv_lhs => rw [←shape,sum_image (by intro i _ j _ eq; exact Nat.add_right_cancel eq)]
    simp [V,g,sum_filter]
  rw [total,show b*q*M=(q*M)*b by ring,tile_sum_complex g (q*M) b]
  apply sum_congr rfl; intro i _
  rw [tile_sum_complex (fun x => g (q*M*i+x)) q M,sum_comm]
  apply sum_congr rfl; intro r _
  simp only [cell,band,sum_filter]
  apply sum_congr rfl; intro u _
  dsimp only [loc,g]
  rw [show q*M*i+(q*u+r)+1=q*u+(i*(q*M)+r)+1 by ring,show i*(q*M)+q*u+r+1=q*u+(i*(q*M)+r)+1 by ring]

theorem count_partition {A : Finset ℕ} (sub : A⊆Icc 1 (b*q*M)) :
    (∑ i∈range b, ∑ r∈range q, (cell A q M i r).card)=A.card := by
  have h := weight_partition sub (fun _ => (1:ℂ)); simp at h; exact_mod_cast h.symm

theorem table_error {R : ℕ} {A : Finset ℕ} (sub : A⊆Icc 1 (b*q*M))
    (cell_bound : ∀ i r, (cell A q M i r).card≤R) (f : ℕ → ℂ) (z : ℕ → ℕ → ℂ) {ε : ℝ}
    (bounded : ∀ i<b, ∀ r<q, ‖z i r‖≤1)
    (approximation : ∀ i<b, ∀ r<q, ∀ u∈cell A q M i r, ‖f (loc i r u q M)-z i r‖≤ε) :
    ‖(∑ x∈A,f x)-(R:ℂ)*(∑ i∈range b, ∑ r∈range q, z i r)‖≤
      A.card*ε+((b*q*R:ℕ):ℝ)-A.card := by
  let n (i r : ℕ) := (cell A q M i r).card
  have cap (i r : ℕ) : n i r≤R := cell_bound i r
  have cnt : (∑ i∈range b, ∑ r∈range q, n i r)=A.card := count_partition sub
  have row (i r : ℕ) (hi : i<b) (hr : r<q) :
      ‖(∑ u∈cell A q M i r, f (loc i r u q M))-(R:ℂ)*z i r‖≤n i r*ε+(R:ℝ)-n i r := by
    have near := (norm_sum_le _ _).trans (sum_le_sum (s:=cell A q M i r) (fun u hu => approximation i hi r hr u hu))
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at near
    change ‖_-(n i r:ℂ)*z i r‖≤(n i r:ℝ)*ε at near
    have delta : ‖(n i r:ℂ)*z i r-(R:ℂ)*z i r‖≤(R:ℝ)-n i r := by
      rw [←sub_mul,norm_mul,show (n i r:ℂ)-(R:ℂ)=(((n i r:ℝ)-R):ℝ) by push_cast; rfl,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast cap i r)),neg_sub]
      simpa using mul_le_mul_of_nonneg_left (bounded i hi r hr) (sub_nonneg.mpr (by exact_mod_cast cap i r) : 0≤(R:ℝ)-n i r)
    have tri := norm_add_le ((∑ u∈cell A q M i r,f (loc i r u q M))-(n i r:ℂ)*z i r)
      ((n i r:ℂ)*z i r-(R:ℂ)*z i r)
    rw [sub_add_sub_cancel] at tri
    linarith only [tri,near,delta]
  rw [weight_partition sub]
  simp only [mul_sum,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have le := sum_le_sum (s:=range b) (fun i hi => (norm_sum_le _ _).trans (sum_le_sum (s:=range q) (fun r hr => row i r (mem_range.mp hi) (mem_range.mp hr))))
  apply le.trans
  simp only [sum_sub_distrib,sum_add_distrib,←sum_mul,sum_const,card_range,nsmul_eq_mul]
  have realcnt : (∑ i∈range b, ∑ r∈range q, (n i r:ℝ))=A.card := by exact_mod_cast cnt
  rw [realcnt]; push_cast; ring_nf; rfl
theorem grid_error {k : ℕ} (hk : 2≤k) (hq : 0<q) {A : Finset ℕ} (sub : A⊆Icc 1 (b*q*M))
    (free : (A:Set ℕ).IsAPOfLengthFree k) (f : ℕ → ℂ) (z : ℕ → ℕ → ℂ) {ε : ℝ}
    (bounded : ∀ i<b, ∀ r<q, ‖z i r‖≤1)
    (approximation : ∀ i<b, ∀ r<q, ∀ u∈cell A q M i r, ‖f (loc i r u q M)-z i r‖≤ε) :
    ‖(∑ x∈A,f x)-(LTS142.Gap.extrem k M:ℂ)*(∑ i∈range b, ∑ r∈range q, z i r)‖≤
      A.card*ε+((b*q*LTS142.Gap.extrem k M:ℕ):ℝ)-A.card := by
  exact table_error sub (fun i r => band_cap hk hq free _) f z bounded approximation
end LTS142.Charts
