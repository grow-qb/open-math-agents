import IntervalMidpointBasis

namespace LTS142.Rulers

/-- A restricted representation of an integer with bounded separation. -/
def ClosePair (S : ℤ → Prop) (t D : ℤ) : Prop :=
  ∃ a b : ℤ, S a ∧ S b ∧ a+b=t ∧ a≠b ∧ |a-b|≤D

theorem attached_pair {P C : ℤ} (hp : 0<P) (A : Ruler P) (hA : Basis A C)
    (H : ℤ → ℤ → Prop) (t : ℤ) (hc : ∃ j : ℤ, 0≤j ∧ j<C ∧
      ∀ z : ℤ, |z-(t/2)/P|≤1 → H j z) : ClosePair (attached A H) t (2*P) := by
  obtain ⟨j,hj,hc,layer⟩ := hc
  obtain ⟨a,b,hs,ha,hb,hd⟩ := hA j hj hc t
  let x := t/2
  let d := (x-a)%P
  let k := (x-a)/P
  have he : d+P*k=x-a := Int.emod_add_mul_ediv ..
  have hl : 0≤d := Int.emod_nonneg _ hp.ne'
  have hu : d<P := Int.emod_lt_of_pos _ hp
  have hpar : 0≤t-2*x ∧ t-2*x≤1 := by dsimp [x]; omega
  have h₁ : x-d=a+P*k := by omega
  have h₂ : t-x+d=b+P*(-k) := by nlinarith only [he,hs]
  have hne : x-d≠t-x+d := by
    intro eq
    apply hd
    refine ⟨-2*k,?_⟩
    nlinarith only [he,hs,eq]
  refine ⟨x-d,t-x+d,⟨j,?_,?_⟩,⟨j,?_,?_⟩,by omega,hne,by rw [abs_le]; omega⟩
  · rw [h₁,A.periodic]; exact ha
  · apply layer
    simpa only [sub_eq_add_neg] using neighbor_quotient hp (d:=-d) (by rw [abs_le]; omega) x
  · rw [h₂,A.periodic]; exact hb
  · apply layer
    rw [show t-x+d=x+(t-2*x+d) by ring]
    exact neighbor_quotient hp (by rw [abs_le]; omega) x

/-- A four-free integer set covering every signed target of prescribed
size, including odd targets, by close distinct summands. -/
theorem signed_pair_basis (N : ℕ) :
    ∃ S : ℤ → Prop, NoFour S ∧
      ∀ t : ℤ, |t|≤N → ClosePair S t (2*(radius (2*N+1):ℤ)) := by
  let k := depth (2*N+1)
  let b : ℤ := 2^k
  let m := 4*k+6
  let P : ℤ := 6241^(m+1)
  have hp : 0<P := by dsimp [P]; positivity
  have hb : 0<b := by dsimp [b]; positivity
  have hsize := depth_covers (2*N+1)
  have hNk : (2*(N:ℤ)+1)<(2:ℤ)^(k^2) := by exact_mod_cast hsize
  have hlo : (2:ℤ)^(k^2)≤(2*b)^k := by
    rw [pow_two,pow_mul]; exact pow_le_pow_left₀ hb.le (by dsimp [b] at *; omega) k
  obtain ⟨A,hA⟩ := many_rulers m
  let H := guardedLayer b k
  let V := attached A H
  refine ⟨fun x => V (x+N),?_,?_⟩
  · intro x d hall
    apply attached_free hp A H (guarded_free hb k) (x+N) d
    intro i
    change V ((x+N)+(i.val:ℤ)*d)
    rw [add_right_comm]; exact hall i
  · intro t ht
    have ht' := abs_le.mp ht
    let s := t+2*N
    have hs : 0≤s/2 ∧ s/2≤2*N+1 := by dsimp [s]; omega
    have hy₀ : 0≤(s/2)/P := Int.ediv_nonneg hs.1 hp.le
    have hy₁ : (s/2)/P<5*(2*b)^k := by
      have hu : s/2/P≤s/2 := Int.ediv_le_self _ hs.1
      have hpow : 0<(2*b)^k := by positivity
      omega
    obtain ⟨j,hj,hj',hcov⟩ := guarded_cover hb k hy₀ hy₁
    have hc := palette_budget k
    obtain ⟨a,b',ha,hb',hsum,hne,hsep⟩ :=
      attached_pair hp A hA H s ⟨j,hj,hj'.trans_le hc,hcov⟩
    refine ⟨a-N,b'-N,by simpa [V] using ha,by simpa [V] using hb',?_,by omega,?_⟩
    · dsimp [s] at hsum; omega
    · rw [show (a-N)-(b'-N)=a-b' by omega]
      simpa only [radius,P,m,k,Nat.cast_pow,Nat.cast_ofNat] using hsep

end LTS142.Rulers
