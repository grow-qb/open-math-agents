import CyclicAlphabet
import RadixSeparation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace LTS142.TwoArc
open Finset

def total {m n : ℕ} (s : Fin n → Fin (5*m)) : ℤ :=
  ∑ i, weight (9*(m:ℤ)) (symbol m (s i)) (tag m (s i))

theorem total_bounds {m n : ℕ} (hm : Odd m) (s : Fin n → Fin (5*m)) :
    0 ≤ total s ∧ total s ≤ n*(2*(9*(m:ℤ))^2) := by
  constructor
  · exact sum_nonneg fun i _ => (weight_bounds hm (s i)).1
  · have hh := sum_le_sum (s:=univ) fun i _ => (weight_bounds hm (s i)).2
    simpa [total] using hh

def band {m n : ℕ} (R : ℕ) (s : Fin n → Fin (5*m)) : ℕ := 4*(total s).toNat / R^2

theorem band_bounds {m n B R : ℕ} (hm : Odd m) (hr : 0<R) (he : B*R=9*m)
    (s : Fin n → Fin (5*m)) : band R s < 8*n*B^2+1 := by
  have h := (total_bounds hm s).2
  have ht := Int.toNat_of_nonneg (total_bounds hm s).1
  have he' : (B:ℤ)*R=9*m := by exact_mod_cast he
  have hn : 4*(total s).toNat ≤ 8*n*B^2*R^2 := by
    rw [← he'] at h
    exact_mod_cast (by nlinarith only [ht,h] :
      4*(((total s).toNat:ℕ):ℤ) ≤ 8*(n:ℤ)*B^2*R^2)
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0<R^2)).mpr
  rw [Nat.add_mul,one_mul]
  exact lt_of_le_of_lt hn (Nat.lt_add_of_pos_right (by positivity : 0<R^2))

/-- All four totals in one band imply small endpoint curvature. -/
theorem band_upper {m n R l : ℕ} (hm : Odd m) (hr : 0<R)
    (s t u v : Fin n → Fin (5*m))
    (hs : band R s=l) (ht : band R t=l) (hu : band R u=l) (hv : band R v=l) :
    total s+total v-total t-total u < (R:ℤ)^2 := by
  have hb (a : Fin n → Fin (5*m)) (ha : band R a=l) :
      (l:ℤ)*(R:ℤ)^2 ≤ 4*total a ∧ 4*total a < ((l:ℤ)+1)*(R:ℤ)^2 := by
    have ha' : 4*(total a).toNat/R^2=l := ha
    have hv₁ : l*R^2≤4*(total a).toNat := by rw [← ha']; exact Nat.div_mul_le_self ..
    have hv₂ : 4*(total a).toNat<(l+1)*R^2 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
    have he := Int.toNat_of_nonneg (total_bounds hm a).1
    rw [← he]
    exact_mod_cast And.intro hv₁ hv₂
  have hR : (0:ℤ)<R := by exact_mod_cast hr
  nlinarith only [(hb s hs).2,(hb v hv).2,(hb t ht).1,(hb u hu).1,sq_nonneg (R:ℤ)]

def shift {m n : ℕ} (B x : ℕ) (s : Fin n → Fin (5*m)) (i : Fin n) : ZMod (9*m) :=
  code m (s i) - (B:ZMod (9*m))^i.val * x

theorem shift_injective_at {m n : ℕ} (hm : Odd m) (B x : ℕ) :
    Function.Injective (fun s : Fin n → Fin (5*m) => shift B x s) := by
  intro s t h
  funext i
  exact code_injective hm (sub_left_inj.mp (congrFun h i))

/-- At four integer positions in progression, a common shift vector
forces a large increase between inner and outer energies. -/
theorem aligned_lower {m n B R : ℕ} (hm : Odd m) (hB : 0<B) (hr : B*R=9*m)
    (hpow : B^n=9*m) (x d : ℕ) (hd : 0<d) (hdp : d<9*m)
    (s t u v : Fin n → Fin (5*m)) (T : Fin n → ZMod (9*m))
    (hs : shift B x s=T) (ht : shift B (x+d) t=T)
    (hu : shift B (x+2*d) u=T) (hv : shift B (x+3*d) v=T) :
    (R:ℤ)^2 ≤ total s+total v-total t-total u := by
  have copy (a : Fin n → Fin (5*m)) (y : ℕ) (h : shift B y a=T) (i : Fin n) :
      code m (a i)=T i+(B:ZMod (9*m))^i.val*y := sub_eq_iff_eq_add.mp (congrFun h i)
  have hstep (i : Fin n) : ((symbol m (t i)-symbol m (s i):ℤ):ZMod (9*m))=
      (B:ZMod (9*m))^i.val*(d:ZMod (9*m)) := by
    rw [Int.cast_sub]; change code m (t i)-code m (s i)=_
    rw [copy _ _ ht,copy _ _ hs]; push_cast; ring
  have hd' : (d:ZMod (9*m))≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun h => (Nat.le_of_dvd hd h).not_gt hdp
  obtain ⟨i,hi⟩ := radix_separation hB hr hpow hd' _ hstep
  have hm₁ (j : Fin n) : code m (s j)+code m (u j)=2*code m (t j) := by
    rw [copy _ _ hs,copy _ _ hu,copy _ _ ht]; push_cast; ring
  have hm₂ (j : Fin n) : code m (t j)+code m (v j)=2*code m (u j) := by
    rw [copy _ _ ht,copy _ _ hv,copy _ _ hu]; push_cast; ring
  have hsum := sum_le_sum (s:=univ) fun j _ => score_modular hm (s j) (t j) (u j) (v j) (hm₁ j) (hm₂ j)
  have hone : (symbol m (t i)-symbol m (s i))^2 ≤ ∑ j, (symbol m (t j)-symbol m (s j))^2 :=
    single_le_sum (f:=fun j => (symbol m (t j)-symbol m (s j))^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
  simp only [sum_sub_distrib,sum_add_distrib] at hsum
  exact hi.trans (hone.trans hsum)

end LTS142.TwoArc
