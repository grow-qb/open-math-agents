import DigitDerivative

namespace LTS142.DigitBox
open Finset Erdos142Fourier LTS142.Quadratic
variable {p : ℕ} [NeZero p]

theorem near_one_sum (S : Finset ℕ) (g : ℕ → ℂ) (h : ∀ u∈S, ‖g u-1‖≤1/2) :
    (S.card:ℝ)≤2*‖∑ u∈S, g u‖ := by
  have est := (norm_sum_le S (fun u => g u-1)).trans (sum_le_sum h)
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at est
  have d := norm_sub_norm_le ((S.card:ℕ):ℂ) (∑ u∈S, g u)
  rw [Complex.norm_natCast,norm_sub_rev] at d
  linarith only [est,d]

theorem strong_point {m r s : ℕ} (hm : 0<m) (room : 128*m^2≤p) (hr : 2*r≤m) (hs : 2*s≤m) :
    (m:ℝ)^2≤8*‖derivative (standardCharacter p) (signal (standardCharacter p) m)
      (place (4*m) r s) (2*(s:ZMod p))‖ := by
  let χ := standardCharacter p
  have sq : 0<m^2 := by positivity
  have pp : 0<(p:ℝ) := by exact_mod_cast NeZero.pos p
  have cost : 64*(m:ℝ)^2≤p := by exact_mod_cast (show 64*m^2≤p by omega)
  have near := near_one_sum (range (m-r)) (fun u => χ.val (2*(s:ZMod p)*(u:ZMod p))) (by
    intro u hu
    have v := nat_phase χ (2*s*u); push_cast at v
    have h := (mul_le_mul_of_nonneg_left (generator_bound (p:=p) (by omega)) (by positivity : 0≤2*(s:ℝ)*u))
    change _≤_ at v
    apply (v.trans h).trans
    rw [←mul_div_assoc,div_le_iff₀ pp]
    have su := Nat.mul_le_mul (show s≤m by omega) (show u≤m by have z:=mem_range.mp hu; omega)
    have sreal : (s:ℝ)*u≤(m:ℝ)*m := by exact_mod_cast su
    nlinarith only [cost,sreal])
  rw [card_range] at near
  rw [derivative_formula _ (by omega : 16*m^2≤p) (by omega) (by omega),norm_mul,norm_mul,
    (standardCharacter p).norm_one,one_mul,Complex.norm_natCast]
  have h1 : (m:ℝ)≤2*(m-r:ℕ) := by exact_mod_cast (show m≤2*(m-r) by omega)
  have h2 : (m:ℝ)≤2*(m-s:ℕ) := by exact_mod_cast (show m≤2*(m-s) by omega)
  have prod := mul_le_mul h2 h1 (Nat.cast_nonneg m) (by positivity)
  have mult := mul_le_mul_of_nonneg_left near (Nat.cast_nonneg (α:=ℝ) (m-s))
  change _≤8*((m-s:ℕ)*‖∑ u∈range (m-r), χ.val (2*(s:ZMod p)*(u:ZMod p))‖)
  nlinarith only [prod,mult]

def frequency (m : ℕ) (h : ZMod p) : ZMod p := 2*((h.val/(4*m):ℕ):ZMod p)

theorem frequency_at {m r s : ℕ} (hm : 0<m) (room : 16*m^2≤p) (hr : r<m) (hs : s<m) :
    frequency m (place (p:=p) (4*m) r s)=2*(s:ZMod p) := by
  have z := (placement_bound (by omega : r<2*m) (by omega : s<2*m)).trans_le room
  unfold frequency place
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt z,Nat.add_mul_div_left _ _ (by omega : 0<4*m),
    Nat.div_eq_of_lt (by omega : r<4*m),Nat.zero_add]


noncomputable def strongShifts (p m : ℕ) [NeZero p] :=
  (grid ((m+1)/2)).image fun w => place (p:=p) (4*m) w.1 w.2

theorem strong_size {m : ℕ} (hm : 0<m) (room : 16*m^2≤p) :
    (strongShifts p m).card=((m+1)/2)^2 := by
  unfold strongShifts
  rw [card_image_of_injOn,grid_size]
  apply (grid_embedding room).mono
  intro w hw; obtain ⟨h1,h2⟩ := mem_product.mp hw
  exact mem_product.mpr ⟨mem_range.mpr (by have z:=mem_range.mp h1; omega),
    mem_range.mpr (by have z:=mem_range.mp h2; omega)⟩

theorem mass_on_shifts {m : ℕ} (hm : 0<m) (room : 128*m^2≤p) :
    (m:ℝ)^6≤256*∑ h∈strongShifts p m, ‖derivative (standardCharacter p)
      (signal (standardCharacter p) m) h (frequency m h)‖^2 := by
  let w (h : ZMod p) := ‖derivative (standardCharacter p) (signal (standardCharacter p) m) h (frequency m h)‖
  have step {h : ZMod p} (hh : h∈strongShifts p m) : (m:ℝ)^4≤64*w h^2 := by
    obtain ⟨⟨r,s⟩,hrs,rfl⟩ := mem_image.mp hh
    obtain ⟨hr,hs⟩ := mem_product.mp hrs
    simp only [mem_range] at hr hs
    have pt := strong_point (p:=p) (r:=r) (s:=s) hm room (by omega) (by omega)
    dsimp only [w]; rw [frequency_at hm (by omega) (by omega) (by omega)]
    nlinarith only [pow_le_pow_left₀ (sq_nonneg (m:ℝ)) pt 2]
  have total := sum_le_sum (s:=strongShifts p m) (fun h hh => step hh)
  rw [sum_const,nsmul_eq_mul,strong_size hm (by omega),←mul_sum] at total
  push_cast at total
  have width : (m:ℝ)≤2*((m+1)/2:ℕ) := by exact_mod_cast (show m≤2*((m+1)/2) by omega)
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg m) width 2
  have prod := mul_le_mul_of_nonneg_right sq (show 0≤(m:ℝ)^4 by positivity)
  change _≤256*∑ h∈strongShifts p m, w h^2
  nlinarith only [total,prod]

end LTS142.DigitBox
