import ThreeLayerSeparation

namespace LTS142.ThreeLayer
open Finset

theorem total_bounds {R n : ℕ} (hR : 0<R) (s : Fin n → Symbol R) :
    0≤total s ∧ total s≤n*(943718401*(6144*(R:ℤ))^2) := by
  have hb (i : Fin n) := energy_bounds (by positivity) (symbol_cell hR (s i))
  constructor
  · exact sum_nonneg fun i _ => (hb i).1
  · have hh := sum_le_sum (s:=univ) fun i _ => (hb i).2
    simpa [total] using hh

def band {R n : ℕ} (U : ℕ) (s : Fin n → Symbol R) : ℕ := 128*(total s).toNat/U^2

theorem band_bound {R n B U : ℕ} (hR : 0<R) (hU : 0<U) (he : B*U=6144*R)
    (s : Fin n → Symbol R) : band U s<120795955328*n*B^2+1 := by
  have h := (total_bounds hR s).2
  have ht := Int.toNat_of_nonneg (total_bounds hR s).1
  have he' : (B:ℤ)*U=6144*R := by exact_mod_cast he
  have hn : 128*(total s).toNat≤120795955328*n*B^2*U^2 := by
    rw [← he'] at h
    exact_mod_cast (by nlinarith only [ht,h] :
      128*(((total s).toNat:ℕ):ℤ)≤120795955328*(n:ℤ)*B^2*U^2)
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0<U^2)).mpr
  rw [Nat.add_mul,one_mul]
  exact lt_of_le_of_lt hn (Nat.lt_add_of_pos_right (by positivity : 0<U^2))

theorem same_band {R n U l : ℕ} (hR : 0<R) (hU : 0<U)
    (s t u : Fin n → Symbol R) (hs : band U s=l) (ht : band U t=l) (hu : band U u=l) :
    64*(total s+total u-2*total t)<(U:ℤ)^2 := by
  have hb (a : Fin n → Symbol R) (ha : band U a=l) :
      (l:ℤ)*(U:ℤ)^2≤128*total a ∧ 128*total a<((l:ℤ)+1)*(U:ℤ)^2 := by
    have hh : 128*(total a).toNat/U^2=l := ha
    have hlo : l*U^2≤128*(total a).toNat := by rw [← hh]; exact Nat.div_mul_le_self ..
    have hhi : 128*(total a).toNat<(l+1)*U^2 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
    rw [← Int.toNat_of_nonneg (total_bounds hR a).1]
    exact_mod_cast And.intro hlo hhi
  nlinarith only [(hb s hs).2,(hb u hu).2,(hb t ht).1]

end LTS142.ThreeLayer
