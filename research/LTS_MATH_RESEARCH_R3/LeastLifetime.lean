import MidpointBarrier

namespace LTS142.Rulers
open Finset

/-- Feasibility of the Bellman system on every finite set. -/
theorem admissible_exists (A : Finset ℕ) : ∃ U : ℕ → ℝ, admissible A U := by
  let M := ∑ a∈A, a
  refine ⟨quad 0 M,?_,?_⟩
  · intro x hx
    have hh : x≤M := single_le_sum (f:=id) (fun i _ => Nat.zero_le i) hx
    have hh' : (x:ℝ)≤M := by exact_mod_cast hh
    simp only [quad,Nat.cast_zero,sub_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hh')
  · intro x _ d hd hd' _ _
    have hh := quad_midpoint (l:=0) (r:=M) (x:=x) hd'
    have one : (1:ℝ)≤d := by exact_mod_cast hd
    nlinarith only [hh,mul_le_mul one one (by norm_num) (Nat.cast_nonneg _)]

def valuesAt (A : Finset ℕ) (x : ℕ) : Set ℝ := {u | ∃ U : ℕ → ℝ, admissible A U ∧ U x=u}

/-- Least nonnegative Bellman supersolution on the selected vertices. -/
noncomputable def lifetime (A : Finset ℕ) (x : ℕ) : ℝ := sInf (valuesAt A x)

theorem values_nonempty (A : Finset ℕ) (x : ℕ) : (valuesAt A x).Nonempty := by
  obtain ⟨U,hU⟩ := admissible_exists A
  exact ⟨U x,U,hU,rfl⟩

theorem lifetime_le {A : Finset ℕ} {U : ℕ → ℝ} (hU : admissible A U) {x : ℕ} (hx : x∈A) :
    lifetime A x≤U x := by
  have hb : BddBelow (valuesAt A x) := by
    refine ⟨0,?_⟩
    rintro _ ⟨V,hV,rfl⟩
    exact hV.1 x hx
  exact csInf_le hb ⟨U,hU,rfl⟩

theorem lifetime_admissible (A : Finset ℕ) : admissible A (lifetime A) := by
  constructor
  · intro x hx
    apply le_csInf (values_nonempty A x)
    rintro _ ⟨V,hV,rfl⟩
    exact hV.1 x hx
  · intro x hx d hd hd' ha hb
    have hh : (lifetime A (x-d)+lifetime A (x+d)+2)/2≤lifetime A x := by
      apply le_csInf (values_nonempty A x)
      rintro _ ⟨V,hV,rfl⟩
      linarith only [lifetime_le hV ha,lifetime_le hV hb,hV.2 _ hx _ hd hd' ha hb]
    linarith only [hh]

/-- The average lifetime used in the midpoint-walk criterion. -/
noncomputable def meanLifetime (A : Finset ℕ) : ℝ := (∑ x∈A, lifetime A x)/A.card

theorem lifetime_monotone {A B : Finset ℕ} (hAB : A⊆B) {x : ℕ} (hx : x∈A) :
    lifetime A x≤lifetime B x := by
  have h := lifetime_admissible B
  apply lifetime_le _ hx
  exact ⟨fun a ha => h.1 _ (hAB ha),fun a ha d hd hd' h₁ h₂ =>
    h.2 a (hAB ha) d hd hd' (hAB h₁) (hAB h₂)⟩

end LTS142.Rulers
