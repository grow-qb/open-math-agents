import PrefixBranches
import LifetimeScale

namespace LTS142.Rulers
open Filter

def window (j : ℕ) : ℕ := 2^((j+1)^2+2)

def separation (n : ℕ) : ℕ := 6241^(5*(Nat.log 2 n).sqrt+25)

theorem window_depth (j : ℕ) : depth (2*window j+1)≤j+4 := by
  have hu : 2*window j+1<2^((j+3)^2) := by
    have h : (j+1)^2+2+2≤(j+3)^2 := by nlinarith only [Nat.zero_le j]
    have hh := Nat.pow_le_pow_right (n:=2) (by decide) h
    rw [pow_succ,pow_succ] at hh
    have hp : 0<2^((j+1)^2+2) := Nat.two_pow_pos _
    dsimp [window]; omega
  have hl := Nat.log_lt_of_lt_pow (by omega : 2*window j+1≠0) hu
  have hs := Nat.sqrt_lt'.mpr hl
  unfold depth; omega

theorem window_cost (j : ℕ) :
    (6241:ℤ)^(j+1)*(2*(radius (2*window j+1):ℤ)+2)-2≤6241^(5*j+25) := by
  let R := (radius (2*window j+1):ℤ)
  have hd := window_depth j
  have hR : R≤(6241:ℤ)^(4*(j+4)+7) := by
    dsimp [R,radius]; exact pow_le_pow_right₀ (by decide) (by omega)
  have hpos : 0<R := by dsimp [R,radius]; positivity
  have h₁ : 2*R+2≤6241*((6241:ℤ)^(4*(j+4)+7)) := by omega
  have hh := mul_le_mul_of_nonneg_left h₁ (show 0≤(6241:ℤ)^(j+1) by positivity)
  have he : 5*j+25=(j+1)+(4*(j+4)+7+1) := by omega
  change (6241:ℤ)^(j+1)*(2*R+2)-2≤_
  rw [he,pow_add (6241:ℤ) (j+1),pow_succ (6241:ℤ) (4*(j+4)+7)]
  nlinarith only [hh]

theorem window_contains (n : ℕ) : n≤window (Nat.log 2 n).sqrt := by
  have h := depth_covers n
  exact h.le.trans (Nat.pow_le_pow_right (by decide) (by dsimp [depth]; omega))

theorem separation_subpower (t : ℕ) : ∀ᶠ n : ℕ in atTop, separation n^t≤n := by
  apply eventually_atTop.mpr
  let K := 600*(t+1)
  refine ⟨2^(K^2),?_⟩
  intro n hn
  have hpos : 0<n := (Nat.two_pow_pos _).trans_le hn
  let s := (Nat.log 2 n).sqrt
  have hlog := (Nat.le_log_iff_pow_le (by decide : 1<2) hpos.ne').mpr hn
  have hK : K≤s := Nat.le_sqrt'.mpr hlog
  have hsq : s*s≤Nat.log 2 n := Nat.sqrt_le _
  have hunit : 1≤s := by dsimp [K] at hK; omega
  have hsmall : 13*(5*s+25)*t≤s*s := by
    have h₁ := Nat.mul_le_mul_left s hK
    have h₂ := Nat.mul_le_mul_right t hunit
    dsimp only [K] at h₁
    nlinarith only [h₁,h₂,Nat.zero_le s,Nat.zero_le (s*t)]
  calc
    _ ≤ (((2:ℕ)^13)^(5*s+25))^t := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide) _) _
    _ = 2^(13*(5*s+25)*t) := by rw [← pow_mul,← pow_mul,mul_assoc]
    _ ≤ 2^(Nat.log 2 n) := Nat.pow_le_pow_right (by decide) (hsmall.trans hsq)
    _ ≤ n := Nat.pow_log_le_self 2 hpos.ne'

/-- One four-free integer set works simultaneously at every scale. -/
theorem global_close_pairs :
    ∃ V : ℤ → Prop, NoFour V ∧ ∀ n : ℕ, ClosePair V n (separation n) := by
  choose H hfree hcover using fun j => signed_pair_basis (window j)
  obtain ⟨A,hA⟩ := many_rulers 0
  change Ruler 6241 at A
  change Basis A 2 at hA
  let V (x : ℤ) := ∃ j : ℕ, branch A j (H j) x
  refine ⟨V,branches_free (by decide) A H hfree,?_⟩
  intro n
  let j := (Nat.log 2 n).sqrt
  have ht : 4≤(window j:ℤ) := by
    exact_mod_cast (show 2^2≤window j from Nat.pow_le_pow_right (by decide) (by omega))
  have hsize : |(n:ℤ)|≤window j := by simpa only [Int.abs_natCast] using (Int.ofNat_le.mpr (window_contains n))
  obtain ⟨a,b,ha,hb,hs,hn,hd⟩ := branch_close (by decide) A hA ht (H j) (hcover j) j n hsize
  refine ⟨a,b,⟨j,ha⟩,⟨j,hb⟩,hs,hn,hd.trans ?_⟩
  simpa only [separation,j,Nat.cast_pow,Nat.cast_ofNat] using window_cost j

/-- A single four-term-free set of natural numbers represents every
sufficiently large integer as a sum of distinct, subpower-close terms. -/
theorem infinite_restricted_basis :
    ∃ A : Set ℕ, A.IsAPOfLengthFree (4:ℕ) ∧ ∀ᶠ n : ℕ in atTop,
      ∃ a∈A, ∃ b∈A, a+b=n ∧ a<b ∧ b-a≤separation n := by
  obtain ⟨V,hV,hc⟩ := global_close_pairs
  let A : Set ℕ := {u | V u}
  refine ⟨A,?_,?_⟩
  · apply (Erdos142Ambient.official_free_iff _ 4 (by decide)).mpr
    intro x d hd ha
    have hh : (d:ℤ)=0 := by
      apply hV (x:ℤ) (d:ℤ)
      intro i
      have hj : V ((x+i.val*d:ℕ):ℤ) := ha i.val i.isLt
      simpa using hj
    omega
  · filter_upwards [separation_subpower 1] with n hsep
    rw [pow_one] at hsep
    obtain ⟨a,b,ha,hb,hs,hn,hd⟩ := hc n
    obtain ⟨hl,hu⟩ := abs_le.mp hd
    have a₀ : 0≤a := by omega
    have b₀ : 0≤b := by omega
    have ha' : a.toNat∈A := by change V (a.toNat:ℤ); rwa [Int.toNat_of_nonneg a₀]
    have hb' : b.toNat∈A := by change V (b.toNat:ℤ); rwa [Int.toNat_of_nonneg b₀]
    rcases lt_or_gt_of_ne hn with hab|hba
    · exact ⟨a.toNat,ha',b.toNat,hb',by omega,by omega,by omega⟩
    · exact ⟨b.toNat,hb',a.toNat,ha',by omega,by omega,by omega⟩

/-- A three-free set cannot even be a restricted asymptotic additive
basis without a separation constraint: doubling its own large element
would put that element in the middle of a forbidden triple. -/
theorem no_three_restricted_basis (A : Set ℕ) (hf : A.IsAPOfLengthFree (3:ℕ)) :
    ¬ ∀ᶠ n : ℕ in atTop, ∃ a∈A, ∃ b∈A, a+b=n ∧ a<b := by
  intro h
  obtain ⟨n,hall⟩ := eventually_atTop.mp h
  obtain ⟨a,_,b,hb,he,hab⟩ := hall (2*n+2) (by omega)
  obtain ⟨u,hu,v,hv,hs,huv⟩ := hall (2*b) (by omega)
  apply (Erdos142Ambient.official_free_iff _ 3 (by decide)).mp hf u (b-u) (by omega)
  intro i hi
  interval_cases i
  · simpa using hu
  · rw [show u+1*(b-u)=b by omega]; exact hb
  · rw [show u+2*(b-u)=v by omega]; exact hv

end LTS142.Rulers
