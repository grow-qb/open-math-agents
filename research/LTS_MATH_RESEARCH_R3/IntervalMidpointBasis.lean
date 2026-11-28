import BufferedLayers
import ProgressionBridge
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

namespace LTS142.Rulers
open Finset

def depth (N : ℕ) := (Nat.log 2 N).sqrt+1

def radius (N : ℕ) : ℕ := 6241^(4*depth N+7)

theorem depth_covers (N : ℕ) : N<2^(depth N)^2 := by
  have hl := Nat.lt_pow_succ_log_self (by decide : 1<2) N
  have hs := Nat.lt_succ_sqrt' (Nat.log 2 N)
  exact hl.trans_le (Nat.pow_le_pow_right (by decide) (show (Nat.log 2 N).succ≤(depth N)^2 from hs))

theorem palette_budget (k : ℕ) :
    5*((2:ℤ)^k*((k:ℤ)*(2*2^k)^2+1))≤2^(4*k+7) := by
  have h : (k:ℤ)≤(2:ℤ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hp : 0<(2:ℤ)^k := by positivity
      rw [Nat.cast_succ,pow_succ]; omega
  have hp : 0<(2:ℤ)^k := by positivity
  rw [pow_add,show 4*k=k*4 by omega,pow_mul]
  have hh := mul_le_mul_of_nonneg_right h (sq_nonneg (2*(2:ℤ)^k))
  have hhh := mul_le_mul_of_nonneg_left hh hp.le
  have hlarge : (1:ℤ)≤((2:ℤ)^k)^3 := by
    have hpos := pow_pos hp 3
    omega
  have hbig := mul_le_mul_of_nonneg_left hlarge hp.le
  nlinarith only [hhh,hbig,hp]

theorem integer_local_basis (N : ℕ) :
    ∃ S : ℤ → Prop, NoFour S ∧ ∀ x : ℤ, 0≤x → x≤N →
      ∃ d : ℤ, 0<d ∧ d<(radius N:ℤ) ∧ S (x-d) ∧ S (x+d) := by
  let k := depth N
  have hk := depth_covers N
  have hh : (N:ℤ)<(2:ℤ)^(k^2) := by exact_mod_cast hk
  have hb : 0<(2:ℤ)^k := by positivity
  have hbudget := palette_budget k
  obtain ⟨S,hS,hs⟩ := finite_local_basis hb k (4*k+6) hbudget
  have hlo : (2:ℤ)^(k^2)≤(2*2^k)^k := by
    rw [pow_two,pow_mul]
    exact pow_le_pow_left₀ hb.le (by omega) k
  have hp : 0<(6241:ℤ)^(4*k+6+1) := by positivity
  have hU : 0<(2*(2:ℤ)^k)^k := by positivity
  refine ⟨S,hS,?_⟩
  intro x hx hx'
  have hcmp := mul_le_mul_of_nonneg_left (show (1:ℤ)≤6241^(4*k+6+1) by omega) hU.le
  obtain ⟨d,hd,hur,ha,hb'⟩ := hs x hx (by nlinarith only [hh,hlo,hx',hcmp,hU])
  exact ⟨d,hd,by simpa only [radius,Nat.cast_pow,Nat.cast_ofNat,k] using hur,ha,hb'⟩

/-- A four-free subset of the original natural interval whose short
restricted sumset reaches every interior center, including centers
outside the subset itself. -/
theorem interval_local_basis (N : ℕ) :
    ∃ A⊆Icc 1 N, (A:Set ℕ).IsAPOfLengthFree (4:ℕ) ∧
      ∀ x : ℕ, radius N≤x → x+radius N≤N →
        ∃ d : ℕ, 0<d ∧ d<radius N ∧ x-d∈A ∧ x+d∈A := by
  classical
  obtain ⟨S,hfree,hcover⟩ := integer_local_basis N
  let A := (Icc 1 N).filter fun x : ℕ => S (x:ℤ)
  refine ⟨A,filter_subset _ _,?_,?_⟩
  · apply (Erdos142Ambient.official_free_iff _ 4 (by decide)).mpr
    intro x d hd hall
    have he : (d:ℤ)=0 := by
      apply hfree (x:ℤ) (d:ℤ)
      intro i
      have hh := (mem_filter.mp (show x+i.val*d∈A from hall i.val i.isLt)).2
      simpa using hh
    omega
  · intro x hl hu
    have hn : x≤N := by omega
    obtain ⟨d,hd,hr,ha,hb⟩ := hcover x (by positivity) (by exact_mod_cast hn)
    refine ⟨d.toNat,by omega,by omega,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩⟩
    · convert ha using 1 <;> omega
    · convert hb using 1 <;> omega

end LTS142.Rulers
