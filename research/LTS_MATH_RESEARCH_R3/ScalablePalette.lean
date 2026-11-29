import CyclicGuards
import GuardLabels
import IntervalMidpointBasis

namespace LTS142.Rulers

def highWidth (n : ℕ) : ℕ := 20*(2*2^n)^n

def guardCount (n : ℕ) : ℕ := 4*(5*(2^n*(n*(2*2^n)^2+1)))

def prefixWidth (n : ℕ) : ℕ := 79*6241^(8*n+18)

def gridPeriod (n : ℕ) : ℕ := prefixWidth n*(highWidth n*highWidth n)

theorem guard_count_bound (n : ℕ) : guardCount n≤2^(4*n+9) := by
  have h : 5*(2^n*(n*(2*2^n)^2+1))≤2^(4*n+7) := by exact_mod_cast palette_budget n
  unfold guardCount
  rw [show 4*n+9=(4*n+7)+2 by omega,pow_add]
  nlinarith only [h]

theorem width_formula (n : ℕ) : highWidth n=20*2^((n+1)*n) := by
  unfold highWidth; rw [pow_mul,pow_succ]; ring

theorem grid_period_bound (n : ℕ) : gridPeriod n≤2^(2*n^2+106*n+251) := by
  have hp : prefixWidth n≤2^(7+13*(8*n+18)) := by
    unfold prefixWidth; rw [pow_add (2:ℕ) 7 (13*(8*n+18)),pow_mul (2:ℕ) 13 (8*n+18)]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  have hq : highWidth n≤2^(5+(n+1)*n) := by
    rw [width_formula,pow_add (2:ℕ) 5 ((n+1)*n)]; exact Nat.mul_le_mul_right _ (by decide)
  have h := Nat.mul_le_mul hp (Nat.mul_le_mul hq hq)
  rw [← pow_add (2:ℕ) (5+(n+1)*n) (5+(n+1)*n),← pow_add] at h
  convert h using 1; congr 1; ring

/-- Trade a low prefix of exponential-in-n length for a palette whose
number of colors is within an exponential-in-n factor of 2^(n²). -/
theorem grid_cross_palette (n : ℕ) :
    ∃ (J : ℕ) (R : Ruler (gridPeriod n)), highWidth n≤guardCount n*J ∧ CrossBasis R J := by
  have hK : 0<guardCount n := by unfold guardCount; positivity
  have hQ : 0<highWidth n := by unfold highWidth; positivity
  have hP : 0<prefixWidth n := by unfold prefixWidth; positivity
  have hp : (0:ℤ)<prefixWidth n := by exact_mod_cast hP
  have hq : (0:ℤ)<highWidth n := by exact_mod_cast hQ
  have hk : (0:ℤ)<guardCount n := by exact_mod_cast hK
  have hv : (4*sectorWidth (2^n) n:ℤ)=highWidth n := by
    simp only [sectorWidth,highWidth,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; ring
  have hw : (4*layerCount (2^n) n:ℤ)=guardCount n := by
    simp [layerCount,guardCount]
  let G : Guards (highWidth n:ℤ) (guardCount n) := hv ▸ hw ▸ (cyclic_guards (b:=2^n) (by positivity) n)
  obtain ⟨J,E,hJ,he⟩ := largest_guard hK G
  obtain ⟨A,hA⟩ := paired_supply (8*n+17)
  have hcast : (79*6241^(8*n+17+1):ℤ)=prefixWidth n  := by
    simp only [prefixWidth,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hlim : (guardCount n:ℤ)*(guardCount n:ℤ)≤(2:ℤ)^(8*n+17+1) := by
    have hc := guard_count_bound n
    have hh := Nat.mul_le_mul hc hc
    rw [← pow_add] at hh
    rw [show (4*n+9)+(4*n+9)=8*n+17+1 by omega] at hh
    exact_mod_cast hh
  obtain ⟨A',hA'⟩ : ∃ A' : Ruler (prefixWidth n), Paired A' (2^(8*n+17+1)) :=
    hcast ▸ (show ∃ A' : Ruler (79*6241^(8*n+17+1)), Paired A' (2^(8*n+17+1)) from ⟨A,hA⟩)
  have hgood := cross_supply_all hp hq hk hlim A' hA' G E he
  have hp' : ((prefixWidth n:ℤ)*(highWidth n*highWidth n:ℤ))=gridPeriod n := by simp only [gridPeriod,Nat.cast_mul]
  obtain ⟨R,hR⟩ : ∃ R : Ruler (gridPeriod n), CrossBasis R J := by
    rw [← hp']; exact ⟨_,hgood⟩
  exact ⟨J,R,hJ,hR⟩

theorem grid_palette (n : ℕ) :
    ∃ (J : ℕ) (R : Ruler (gridPeriod n)), highWidth n≤guardCount n*J ∧ Basis R J := by
  obtain ⟨J,R,hJ,h⟩ := grid_cross_palette n
  exact ⟨J,R,hJ,cross_diagonal h⟩

end LTS142.Rulers
