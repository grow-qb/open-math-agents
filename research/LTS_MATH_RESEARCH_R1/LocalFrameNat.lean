import Std

/-! Integer-numerator implementation of the local three-term count. The window
`[0,2*m]` is centered at `m`. Dividing its heights by `m` gives the triangular
weights. Ordered endpoints index frames once each, in both orientations. -/
namespace Erdos142LocalNat

def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

theorem sumN_mono {n : Nat} {f g : Nat → Nat}
    (h : ∀ i < n, f i ≤ g i) : sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem sumN_add (n : Nat) (f g : Nat → Nat) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih]; omega

theorem sumN_scale (n c : Nat) (f : Nat → Nat) :
    sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN, ih, Nat.mul_add]

theorem sumN_zero (n : Nat) : sumN n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [sumN] using ih

theorem sumN_single (n x c : Nat) :
    sumN n (fun z => if z = x then c else 0) = if x < n then c else 0 := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    simp only [sumN, ih]
    split <;> split <;> split <;> omega

def height (m x : Nat) : Nat := min x (2*m-x)

theorem height_le (m x : Nat) : height m x ≤ m := by
  unfold height
  omega

def mass (m : Nat) (A : Nat → Bool) :=
  sumN (2*m+1) fun x => if A x then height m x else 0

def active (A : Nat → Bool) (x z : Nat) : Bool :=
  (x+z)%2 == 0 && A x && A ((x+z)/2) && A z

def tripleHeight (m x z : Nat) : Nat :=
  height m x * height m ((x+z)/2) * height m z

def actualCell (m : Nat) (A : Nat → Bool) (x z : Nat) :=
  if active A x z then tripleHeight m x z else 0

def offCell (A : Nat → Bool) (x z : Nat) : Nat :=
  if active A x z && x != z then 1 else 0

def countGrid (n : Nat) (f : Nat → Nat → Nat) : Nat :=
  sumN n fun x => sumN n (f x)

def weightedCount (m : Nat) (A : Nat → Bool) :=
  countGrid (2*m+1) (actualCell m A)

def offCount (m : Nat) (A : Nat → Bool) :=
  countGrid (2*m+1) (offCell A)

theorem cell_upper (m : Nat) (A : Nat → Bool) (x z : Nat) :
    actualCell m A x z ≤
      (if z = x then m*m*(if A x then height m x else 0) else 0)
      + m^3 * offCell A x z := by
  by_cases h : active A x z = true
  · have hx : A x = true := by
      have hh := h
      simp only [active, Bool.and_eq_true] at hh
      exact hh.1.1.2
    by_cases he : z = x
    · subst z
      simp only [actualCell, h, if_true, offCell, bne_self_eq_false, Bool.and_false,
        Bool.false_eq_true, if_false, Nat.mul_zero, Nat.add_zero, hx]
      unfold tripleHeight
      calc
        _ ≤ height m x * m * m := Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (height_le m _)) (height_le m _)
        _ = _ := by ac_rfl
    · have hne : (x != z) = true := by simp [Ne.symm he]
      simp [actualCell, h, he, offCell, hne, tripleHeight, Nat.pow_succ]
      exact Nat.mul_le_mul (Nat.mul_le_mul (height_le m _) (height_le m _)) (height_le m _)
  · simp [actualCell, h]

/-- The diagonal costs at most the weighted mass, in unnormalized integer units.
Every occupied nonzero frame costs at most one after the heights are normalized. -/
theorem weightedCount_le (m : Nat) (A : Nat → Bool) :
    weightedCount m A ≤ m*m * mass m A + m^3 * offCount m A := by
  let n := 2*m+1
  have row (x : Nat) (hx : x < n) :
      sumN n (actualCell m A x) ≤
        m*m*(if A x then height m x else 0) + m^3 * sumN n (offCell A x) := by
    apply Nat.le_trans (sumN_mono (n := n) (g := fun z => (if z = x then m*m*(if A x then height m x else 0) else 0) + m^3 * offCell A x z) (fun z _ => cell_upper m A x z))
    rw [sumN_add, sumN_single, if_pos hx, sumN_scale]
    exact Nat.le_refl _
  unfold weightedCount countGrid
  apply Nat.le_trans (sumN_mono row)
  rw [sumN_add, sumN_scale, sumN_scale]
  exact Nat.le_refl _


theorem sumN_append (start n : Nat) (f : Nat → Nat) :
    sumN (start + n) f = sumN start f + sumN n (fun i => f (start+i)) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    change sumN (start+n) f + f (start+n) = sumN start f + (sumN n (fun i => f (start+i)) + f (start+n))
    rw [ih, Nat.add_assoc]

theorem sumN_window_le {start n total : Nat} (h : start+n ≤ total) (f : Nat → Nat) :
    sumN n (fun i => f (start+i)) ≤ sumN total f := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  rw [hk, sumN_append, sumN_append start n]
  omega

theorem grid_mono {n : Nat} {f g : Nat → Nat → Nat}
    (h : ∀ i < n, ∀ j < n, f i j ≤ g i j) :
    countGrid n f ≤ countGrid n g := by
  exact sumN_mono fun i hi => sumN_mono fun j hj => h i hi j hj

theorem grid_scale (n c : Nat) (f : Nat → Nat → Nat) :
    countGrid n (fun i j => c*f i j) = c*countGrid n f := by
  simp only [countGrid, sumN_scale]

theorem grid_window_le {start n total : Nat} (h : start+n ≤ total) (f : Nat → Nat → Nat) :
    countGrid n (fun i j => f (start+i) (start+j)) ≤ countGrid total f := by
  unfold countGrid
  exact Nat.le_trans (sumN_mono (g := fun i => sumN total (f (start+i)))
    (fun i _ => sumN_window_le h (f (start+i)))) (sumN_window_le h (fun i => sumN total (f i)))

def parityCell (x z : Nat) : Nat := if x%2 = z%2 then 1 else 0

theorem sumN_one (n : Nat) : sumN n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumN, ih]

theorem parity_squares (a b : Nat) : (a+b)*(a+b) ≤ 2*(a*a + b*b) := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm k a]
    omega
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm k b]
    omega

/-- Ordered same-parity endpoint pairs account for at least half a square grid. -/
theorem parity_grid (n : Nat) : n*n ≤ 2*countGrid n parityCell := by
  let e := fun x : Nat => if x%2=0 then 1 else 0
  let o := fun x : Nat => if x%2=0 then 0 else 1
  have hp (i j : Nat) : parityCell i j = e i*e j + o i*o j := by
    unfold parityCell e o
    split <;> split <;> split <;> simp_all <;> omega
  have heo : sumN n e + sumN n o = n := by
    rw [← sumN_add]
    have h : (fun i => e i + o i) = fun _ => 1 := by
      funext i
      unfold e o
      split <;> simp
    rw [h, sumN_one]
  have row (i : Nat) :
      sumN n (parityCell i) = e i * sumN n e + o i * sumN n o := by
    simp only [funext (hp i), sumN_add, sumN_scale]
  have hc : countGrid n parityCell = sumN n e * sumN n e + sumN n o * sumN n o := by
    simp only [countGrid, funext row, Nat.mul_comm (e _) (sumN n e),
      Nat.mul_comm (o _) (sumN n o), sumN_add, sumN_scale]
  rw [hc]
  simpa only [heo] using parity_squares (sumN n e) (sumN n o)

theorem central_height {m x : Nat} (h1 : m ≤ 2*x) (h2 : 2*x ≤ 3*m) :
    m ≤ 2*height m x := by
  unfold height
  omega

theorem central_cell (m i j : Nat) (hi : i < m) (hj : j < m) :
    m^3 * parityCell i j ≤
    8 * actualCell m (fun _ => true) (m-m/2+i) (m-m/2+j) := by
  let x := m-m/2+i
  let z := m-m/2+j
  change _ ≤ 8 * actualCell m (fun _ => true) x z
  by_cases h : i%2 = j%2
  · have he : (x+z)%2=0 := by dsimp [x,z]; omega
    have hx : m ≤ 2*height m x := central_height (by dsimp [x]; omega) (by dsimp [x]; omega)
    have hz : m ≤ 2*height m z := central_height (by dsimp [z]; omega) (by dsimp [z]; omega)
    have hy : m ≤ 2*height m ((x+z)/2) :=
      central_height (by dsimp [x,z]; omega) (by dsimp [x,z]; omega)
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz
    simp [parityCell, h, actualCell, active, he, tripleHeight, Nat.pow_succ]
    calc
      _ ≤ _ := hprod
      _ = _ := by change _ = (2*2*2) * _; ac_rfl
  · simp [parityCell, h]

/-- If triangular heights are divided by m, the unnormalized model three-term
count is at least m^2/16. This version clears denominators and includes m=0. -/
theorem model_lower (m : Nat) :
    m^5 ≤ 16 * weightedCount m (fun _ => true) := by
  let f := actualCell m (fun _ => true)
  have h := grid_mono (n := m)
    (f := fun i j => m^3 * parityCell i j)
    (g := fun i j => 8 * f (m-m/2+i) (m-m/2+j))
    (fun i hi j hj => central_cell m i j hi hj)
  rw [grid_scale, grid_scale] at h
  have hw := grid_window_le (start := m-m/2) (n := m) (total := 2*m+1) (by omega) f
  calc
    m^5 = m^3 * (m*m) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    _ ≤ m^3 * (2 * countGrid m parityCell) := Nat.mul_le_mul_left _ (parity_grid m)
    _ = 2 * (m^3 * countGrid m parityCell) := by ac_rfl
    _ ≤ 2 * (8 * countGrid m (fun i j => f (m-m/2+i) (m-m/2+j))) :=
      Nat.mul_le_mul_left _ h
    _ ≤ 2 * (8 * countGrid (2*m+1) f) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw)
    _ = 16 * weightedCount m (fun _ => true) := by
      change 2*(8*_) = (2*8)*_
      exact (Nat.mul_assoc 2 8 _).symm


/-- Integer version of the sparse branch of the local counting alternative.
For m>0, put beta = mass/m^2, divide heights by m, and divide this inequality
by 32*m^9. The gap between the model and the actual progression count is then
at least beta^3*m^2/32. -/
theorem local_deficit (m : Nat) (A : Nat → Bool)
    (hdense : 64*m^3 ≤ (mass m A)^2)
    (hsparse : 64*m^4 * offCount m A ≤ (mass m A)^3) :
    (mass m A)^3 * m^5 + 32*m^6 * weightedCount m A ≤
      32 * (mass m A)^3 * weightedCount m (fun _ => true) := by
  let s := mass m A
  let t := offCount m A
  let u := weightedCount m A
  let w := weightedCount m (fun _ => true)
  change s^3*m^5 + 32*m^6*u ≤ 32*s^3*w
  have h₁ : 64*m^6 * (m*m*s) ≤ s^3*m^5 := by
    calc
      _ = (64*m^3)*(s*m^5) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      _ ≤ s^2*(s*m^5) := Nat.mul_le_mul_right _ hdense
      _ = _ := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have h₂ : 64*m^6 * (m^3*t) ≤ s^3*m^5 := by
    calc
      _ = (64*m^4*t)*m^5 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ hsparse
  have hu : 64*m^6*u ≤ s^3*m^5 + s^3*m^5 := by
    calc
      _ ≤ 64*m^6*(m*m*s + m^3*t) := Nat.mul_le_mul_left _ (weightedCount_le m A)
      _ = _ := Nat.mul_add _ _ _
      _ ≤ _ := Nat.add_le_add h₁ h₂
  have hgap : 32*m^6*u ≤ s^3*m^5 := by
    have h : 64*m^6*u = 2*(32*m^6*u) := by
      change (2*32)*_^_*_ = _
      simp only [Nat.mul_assoc]
    omega
  calc
    _ ≤ s^3*m^5 + s^3*m^5 := Nat.add_le_add_left hgap _
    _ = 2*s^3*m^5 := by rw [Nat.mul_assoc, Nat.two_mul]
    _ ≤ (2*s^3)*(16*w) := Nat.mul_le_mul_left _ (model_lower m)
    _ = 32*s^3*w := by change _ = (2*16)*_^_*_; ac_rfl

end Erdos142LocalNat
