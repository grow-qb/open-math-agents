import GeneralDensityDrops
import NearLinearGap

namespace LTS142.Gap
open Finset Filter LTS142.Rulers

theorem dense_shared {j k L X G K : ℕ} (hk : 2≤k) (kj : k≤j) (jk : j≤k+1) (hl : 6≤L) (hG : 2*G≤extrem j L)
    (hr : 8*K*L*extrem j (2*X)≤X*extrem j L) (hc : 2*K*(2*L+1)≤X) (hfit : 2*L≤X)
    (a : ℕ) : K*(badAt k G a X).card≤X := by
  let B := (extrem j L+1)/2
  have hB : extrem j L≤2*B := by dsimp [B]; omega
  have hB' : 0<B := by have h := (extremal_range (N:=L) (by omega) (by omega : 2≤j)).1; change 0<extrem j L at h; dsimp [B]; omega
  have hf := length_monotone (N:=L) (by omega) (by omega : 2≤j) jk
  have hbudget : G+B≤extrem (k+1) L+1 := by dsimp [B]; omega
  have h := uniform_at hk (by omega : 0<L) hbudget a X
  have sub : extrem k (X+2*L)≤extrem j (2*X) := by
    have hlower := length_monotone (N:=X+2*L) (by omega) hk kj
    apply hlower.trans
    obtain ⟨v,hv⟩ : ∃ v, X+2*L=v+1 := ⟨X+2*L-1,by omega⟩
    obtain ⟨w,hw⟩ : ∃ w, 2*X=w+1 := ⟨2*X-1,by omega⟩
    rw [hv,hw]; exact monotone_positive j (by omega) (by omega)
  have pref := Nat.mul_le_mul_left B hc
  have save := Nat.mul_le_mul_left X hB
  have sub' := Nat.mul_le_mul_left (8*K*L) sub
  have full := Nat.mul_le_mul_left (2*K) h
  apply Nat.le_of_mul_le_mul_left (c:=2*B) _ (by positivity)
  nlinarith only [hr,sub',pref,save,full]

end LTS142.Gap
