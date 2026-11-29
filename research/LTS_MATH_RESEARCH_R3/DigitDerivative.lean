import DigitChirp

namespace LTS142.DigitBox
open Finset Erdos142Fourier LTS142.Quadratic
open scoped ComplexConjugate
variable {p : ℕ} [NeZero p] (χ : Character p)

theorem place_add (M u v r s : ℕ) :
    place (p:=p) M u v+place M r s=place M (u+r) (v+s) := by
  unfold place; push_cast; ring

theorem signal_shift {m u v r s : ℕ} (room : 16*m^2≤p) (hu : u<m) (hv : v<m)
    (hr : r≤m) (hs : s≤m) :
    signal χ m (place (4*m) u v+place (4*m) r s)=
      if u+r<m ∧ v+s<m then localPhase χ m (u+r,v+s) else 0 := by
  rw [place_add]; split_ifs with inside
  · exact signal_at χ (w:=(u+r,v+s)) room (mem_product.mpr ⟨mem_range.mpr inside.1,mem_range.mpr inside.2⟩)
  · apply signal_zero; rintro ⟨x,y⟩ h eq
    obtain ⟨hx,hy⟩ := mem_product.mp h; simp only [mem_range] at hx hy
    obtain ⟨ex,ey⟩ := place_unique (by omega) (by omega)
      ((placement_bound (by omega) (by omega)).trans_le room)
      ((placement_bound (by omega) (by omega)).trans_le room) eq
    apply inside; exact ⟨by omega,by omega⟩

theorem derivative_formula {m r s : ℕ} (room : 16*m^2≤p) (hr : r≤m) (hs : s≤m) :
    derivative χ (signal χ m) (place (4*m) r s) (2*(s:ZMod p))=
    χ.val (-((4*m:ℕ):ZMod p)*(s:ZMod p)^2)*(m-s:ℕ)*
      ∑ u∈range (m-r), χ.val (2*(s:ZMod p)*(u:ZMod p)) := by
  classical
  unfold derivative; simp_rw [mul_assoc]; rw [sum_signal]; unfold grid; rw [sum_product]
  let c := χ.val (-((4*m:ℕ):ZMod p)*(s:ZMod p)^2)
  have one {u v : ℕ} (hu : u<m) (hv : v<m) :
      localPhase χ m (u,v)*(conj (signal χ m (place (4*m) u v+place (4*m) r s))*
        χ.val (2*(s:ZMod p)*place (4*m) u v))=
      if u<m-r ∧ v<m-s then c*χ.val (2*(s:ZMod p)*(u:ZMod p)) else 0 := by
    rw [signal_shift χ room hu hv hr hs]
    by_cases ok : u+r<m ∧ v+s<m
    · rw [if_pos ok,if_pos (by omega)]
      simp only [c,localPhase,χ.conj_neg,←χ.add,place]
      congr 1; push_cast; ring
    · rw [if_neg ok,if_neg (by omega),map_zero,zero_mul,mul_zero]
  calc
    _ = ∑ u∈range m, ∑ v∈range m, if u<m-r ∧ v<m-s then c*χ.val (2*(s:ZMod p)*(u:ZMod p)) else 0 := by
      apply sum_congr rfl; intro u hu; apply sum_congr rfl; intro v hv; simpa only [mul_assoc] using one (mem_range.mp hu) (mem_range.mp hv)
    _ = ∑ u∈range (m-r), ∑ _v∈range (m-s), c*χ.val (2*(s:ZMod p)*(u:ZMod p)) := by
      have cut {n : ℕ} (hn : n≤m) (g : ℕ → ℂ) :
          (∑ i∈range m, if i<n then g i else 0)=∑ i∈range n, g i := by
        rw [←sum_filter]
        have eq : (range m).filter (·<n)=range n := by ext i; simp; omega
        rw [eq]
      simp_rw [ite_and]
      simp only [sum_ite_irrel,sum_const_zero]
      rw [cut (Nat.sub_le _ _)]
      apply sum_congr rfl; intro u _; exact cut (Nat.sub_le _ _) _
    _ = _ := by simp [c,mul_sum,mul_comm,mul_left_comm,mul_assoc]

end LTS142.DigitBox
