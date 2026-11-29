import ExtremalSubadd
import Mathlib.Combinatorics.Additive.AP.Three.Defs
namespace LTS142.Charts
open Finset LTS142.Gap LTS142.Rulers

theorem digit_lock {M u v x y d : ℕ} (hx : x∈Icc 1 M) (hy : y∈Icc 1 M) (hd : d≤M)
    (eq : 2*M*u+x+d=2*M*v+y) : u=v := by
  obtain ⟨xlo,xhi⟩ := mem_Icc.mp hx; obtain ⟨ylo,yhi⟩ := mem_Icc.mp hy
  by_contra ne; rcases lt_or_gt_of_ne ne with l|l
  · have h := Nat.mul_le_mul_left (2*M) (show u+1≤v by omega); rw [Nat.mul_add,Nat.mul_one] at h; omega
  · have h := Nat.mul_le_mul_left (2*M) (show v+1≤u by omega); rw [Nat.mul_add,Nat.mul_one] at h; omega

theorem digit_midpoint {M u v w x y z : ℕ} (hx : x∈Icc 1 M) (hy : y∈Icc 1 M) (hz : z∈Icc 1 M)
    (eq : (2*M*u+x)+(2*M*w+z)=(2*M*v+y)+(2*M*v+y)) : u+w=v+v := by
  obtain ⟨_,_⟩:=mem_Icc.mp hx; obtain ⟨_,_⟩:=mem_Icc.mp hy; obtain ⟨_,_⟩:=mem_Icc.mp hz
  by_contra ne; rcases lt_or_gt_of_ne ne with l|l
  · have h := Nat.mul_le_mul_left (2*M) (show (u+w)+1≤v+v by omega)
    simp only [Nat.mul_add,Nat.mul_one] at h; omega
  · have h := Nat.mul_le_mul_left (2*M) (show (v+v)+1≤u+w by omega)
    simp only [Nat.mul_add,Nat.mul_one] at h; omega

def tiles (B A : Finset ℕ) (M : ℕ) := (B ×ˢ A).image (fun p => 2*M*p.1+p.2)

theorem tile_free {k M : ℕ} (hk : 3≤k) {B A : Finset ℕ} (low : A⊆Icc 1 M)
    (hf : (A:Set ℕ).IsAPOfLengthFree k) (high : ThreeAPFree (B:Set ℕ)) :
    (tiles B A M:Set ℕ).IsAPOfLengthFree k := by
  apply (Erdos142Ambient.official_free_iff _ k (by omega)).mpr
  intro a d hd all
  have repr (i : ℕ) (hi : i<k) : ∃ b∈B, ∃ x∈A, a+i*d=2*M*b+x := by
    obtain ⟨⟨b,x⟩,hin,eq⟩:= mem_image.mp (all i hi)
    exact ⟨b,(mem_product.mp hin).1,x,(mem_product.mp hin).2,eq.symm⟩
  obtain ⟨b,hb,x,hx,e₀⟩ := repr 0 (by omega)
  obtain ⟨c,hc,y,hy,e₁⟩ := repr 1 (by omega)
  obtain ⟨v,hv,z,hz,e₂⟩ := repr 2 (by omega)
  simp only [zero_mul,add_zero,one_mul] at e₀ e₁
  have midpoint := digit_midpoint (u:=b) (v:=c) (w:=v) (low hx) (low hy) (low hz) (by omega)
  have same := high hb hc hv midpoint
  subst c
  have small : d≤M := by have lo:=mem_Icc.mp (low hx); have hi:=mem_Icc.mp (low hy); omega
  have fixed (i : ℕ) : i<k → ∃ u∈A, a+i*d=2*M*b+u := by
    induction i with
    | zero => intro _; exact ⟨x,hx,by simpa using e₀⟩
    | succ i ih =>
      intro hi; obtain ⟨u,hu,eq⟩ := ih (by omega)
      obtain ⟨c,hc,y,hy,step⟩ := repr (i+1) hi
      rw [Nat.succ_mul] at step
      have lock := digit_lock (low hu) (low hy) small (u:=b) (v:=c) (by omega)
      exact ⟨y,hy,by rw [Nat.succ_mul,lock]; omega⟩
  apply (Erdos142Ambient.official_free_iff _ k (by omega)).mp hf x d hd
  intro i hi; obtain ⟨u,hu,eq⟩:=fixed i hi; exact (by rwa [show x+i*d=u by omega])

theorem tile_card {M : ℕ} {A : Finset ℕ} (low : A⊆Icc 1 M) (B : Finset ℕ) :
    (tiles B A M).card=B.card*A.card := by
  rw [tiles,card_image_of_injOn,card_product]
  intro u hu v hv eq
  have lock := digit_lock (low (mem_product.mp hu).2) (low (mem_product.mp hv).2) (Nat.zero_le M)
    (u:=u.1) (v:=v.1) (by simpa using eq)
  exact Prod.ext lock (by change 2*M*u.1+u.2=2*M*v.1+v.2 at eq; rw [lock] at eq; omega)

theorem product_lower {k M L : ℕ} (hk : 3≤k) (hm : 0<M) (hL : 0<L) :
    extrem k M*rothNumberNat L≤extrem k (2*M*L) := by
  obtain ⟨A,ha,hf,top,_⟩ := Erdos142Ambient.official_extremizer hm (show 0<k-1 by omega)
  rw [show k-1+1=k by omega] at hf top
  obtain ⟨B,hb,card,free⟩ := rothNumberNat_spec L
  have inside : tiles B A M⊆Icc 1 (2*M*L) := by
    intro q h; obtain ⟨⟨u,x⟩,pair,rfl⟩ := mem_image.mp h
    have ub := mem_range.mp (hb (mem_product.mp pair).1)
    obtain ⟨lo,hi⟩ := mem_Icc.mp (ha (mem_product.mp pair).2)
    have b := Nat.mul_le_mul_left (2*M) (show u+1≤L by omega); rw [Nat.mul_add,Nat.mul_one] at b
    change 2*M*u+x∈Icc 1 (2*M*L)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have cap := length_cap inside (tile_free hk ha hf free)
  rw [tile_card ha,card,top,mul_comm] at cap; exact cap
end LTS142.Charts
