import UniformChartLoss
namespace LTS142.Charts
open Finset LTS142.Gap LTS142.ScaleLoss

def window (ks : Finset ℕ) (h p : ℕ) := (16*(ks.card*h*p*2^h+h+1))^2
def chartScale (ks : Finset ℕ) (h p j : ℕ) : Prop :=
  ∀ k∈ks, loss k (j+h)-loss k j<1/((p:ℝ)*2^h)

theorem regular_in_every_window (ks : Finset ℕ) (hk : ∀ k∈ks, 3≤k) (h p : ℕ) (hp : 0<p) (a : ℕ) :
    ∃ t<window ks h p, chartScale ks h p (a+t) := by
  let T := 16*(ks.card*h*p*2^h+h+1)
  let m := T^2
  have Tpos : 0<T := by dsimp [T]; omega
  have hT : h≤T := by dsimp [T]; omega
  have Tsq : T≤T^2 := by simpa [pow_two] using Nat.le_mul_self T
  have hreal : (h:ℝ)≤(T:ℝ)^2 := by exact_mod_cast hT.trans Tsq
  have pp : 0<(p:ℝ)*2^h := by positivity
  have root : Real.sqrt (((m+h:ℕ):ℝ)*Real.log 2)≤2*(T:ℝ) := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity,?_⟩
    have b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg (α:=ℝ) (m+h))
    dsimp only [m] at b ⊢; push_cast at b ⊢
    nlinarith only [b,hreal,sq_nonneg (T:ℝ)]
  have mass : (ks.card:ℝ)*h*p*2^h*(1+8*T)<m := by
    have tr : (T:ℝ)=16*((ks.card:ℝ)*h*p*2^h+h+1) := by simp [T]
    have hi : (ks.card:ℝ)*h*p*2^h≤T/16 := by linarith only [tr,Nat.cast_nonneg (α:=ℝ) h]
    have one : (1:ℝ)≤T := by exact_mod_cast Tpos
    have le := mul_le_mul_of_nonneg_right hi (by positivity : 0≤(1:ℝ)+8*T)
    have sq := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α:=ℝ) T)
    dsimp only [m]; push_cast; nlinarith only [le,sq,one]
  have bound : Real.log 2+4*Real.sqrt (((m+h:ℕ):ℝ)*Real.log 2)≤1+8*T := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),root]
  apply some_common_scale ks hk a m h (by positivity)
  rw [one_div,←div_eq_mul_inv,lt_div_iff₀ pp]
  have step := mul_le_mul_of_nonneg_left bound (show 0≤(ks.card:ℝ)*h*p*2^h by positivity)
  nlinarith only [step,mass]

theorem regular_all_charts (ks : Finset ℕ) (hk : ∀ k∈ks, 3≤k) (h p : ℕ) (hp : 0<p) (a : ℕ) :
    ∃ t<window ks h p, ∀ k∈ks, ∀ A : Finset ℕ,
      A⊆Icc 1 (2^(a+t+h)) → (A:Set ℕ).IsAPOfLengthFree k → A.card=extrem k (2^(a+t+h)) →
      ∀ i : Fin (2^h), (p-1)*extrem k (2^(a+t))≤p*(band A (2^h) (2^(a+t)) i).card := by
  obtain ⟨t,ht,hit⟩:=regular_in_every_window ks hk h p hp a
  exact ⟨t,ht,fun k kin A sub free top => all_residues (by have := hk k kin; omega) hp sub free top (hit k kin)⟩
end LTS142.Charts
