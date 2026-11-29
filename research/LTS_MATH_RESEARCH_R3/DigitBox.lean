import AffineCover

namespace LTS142.DigitBox
open Finset Erdos142Fourier LTS142.Quadratic
open scoped ComplexConjugate
variable {p : ℕ} [NeZero p]

def place (M : ℕ) (u v : ℕ) : ZMod p := ((u+M*v:ℕ):ZMod p)

theorem small_cast_inj {x y : ℕ} (hx : x<p) (hy : y<p) (eq : (x:ZMod p)=y) : x=y := by
  have h := congrArg ZMod.val eq
  simpa [ZMod.val_natCast,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using h

theorem place_unique {M u v w z : ℕ} (hu : u<M) (hw : w<M)
    (h : u+M*v<p) (h' : w+M*z<p) (eq : place (p:=p) M u v=place M w z) : u=w ∧ v=z := by
  have two := small_cast_inj h h' eq
  have eqr := congrArg (·%M) two
  simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hw] at eqr
  have hz := Nat.eq_of_mul_eq_mul_left (show 0<M by omega) (show M*v=M*z by omega)
  exact ⟨eqr,hz⟩

def grid (m : ℕ) : Finset (ℕ × ℕ) := range m ×ˢ range m

theorem grid_size (m : ℕ) : (grid m).card=m^2 := by simp [grid,pow_two]

theorem placement_bound {m u v : ℕ} (hu : u<2*m) (hv : v<2*m) :
    u+4*m*v<16*m^2 := by
  have hz := Nat.mul_le_mul_left (4*m) (show v+1≤2*m by omega)
  nlinarith only [hz,hu,Nat.zero_le (m*m)]

theorem grid_embedding {m : ℕ} (room : 16*m^2≤p) :
    Set.InjOn (fun w : ℕ × ℕ => place (p:=p) (4*m) w.1 w.2) (grid m) := by
  rintro ⟨u,v⟩ huv ⟨w,z⟩ hwz eq
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  obtain ⟨hw,hz⟩ := mem_product.mp hwz
  simp only [mem_range] at hu hv hw hz
  obtain ⟨rfl,rfl⟩ := place_unique (by omega) (by omega)
    ((placement_bound (by omega) (by omega)).trans_le room)
    ((placement_bound (by omega) (by omega)).trans_le room) eq
  rfl

noncomputable def localPhase (χ : Character p) (m : ℕ) (w : ℕ × ℕ) :=
  χ.val (((4*m:ℕ):ZMod p)*(w.2:ZMod p)^2)

noncomputable def signal (χ : Character p) (m : ℕ) (x : ZMod p) : ℂ :=
  ∑ w ∈ grid m, if place (4*m) w.1 w.2=x then localPhase χ m w else 0

theorem signal_at (χ : Character p) {m : ℕ} (room : 16*m^2≤p) {w : ℕ × ℕ} (hw : w∈grid m) :
    signal χ m (place (4*m) w.1 w.2)=localPhase χ m w := by
  classical
  unfold signal
  rw [sum_eq_single w]
  · simp
  · intro z hz ne; rw [if_neg (fun e => ne (grid_embedding room hz hw e))]
  · exact fun h => (h hw).elim

theorem signal_zero (χ : Character p) (m : ℕ) {x : ZMod p}
    (none : ∀ w∈grid m, place (4*m) w.1 w.2≠x) : signal χ m x=0 := by
  unfold signal; apply sum_eq_zero; intro w hw; rw [if_neg (none w hw)]

theorem signal_bounded (χ : Character p) {m : ℕ} (room : 16*m^2≤p) (x : ZMod p) :
    ‖signal χ m x‖≤1 := by
  by_cases used : ∃ w∈grid m, place (4*m) w.1 w.2=x
  · obtain ⟨w,hw,rfl⟩ := used
    rw [signal_at χ room hw]; exact (χ.norm_one _).le
  · push Not at used; rw [signal_zero χ m used,norm_zero]; norm_num

theorem sum_signal (χ : Character p) (m : ℕ) (g : ZMod p → ℂ) :
    (∑ x, signal χ m x*g x)=∑ w ∈ grid m, localPhase χ m w*g (place (4*m) w.1 w.2) := by
  classical
  simp only [signal,sum_mul]; rw [sum_comm]
  apply sum_congr rfl; intro w _
  simp [ite_mul]

end LTS142.DigitBox
