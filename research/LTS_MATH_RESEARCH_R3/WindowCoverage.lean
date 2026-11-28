import BufferedRuler
import Mathlib.Data.Nat.Prime.Infinite

namespace LTS142.Coverage
open Finset

theorem width_range {p M : ℕ} (hM : 0<M) (hp : 4*M≤p) :
    let w := p/(4*M)
    0<w ∧ 4*w*M≤p ∧ p≤8*M*w := by
  dsimp
  let w := p/(4*M)
  have hpos : 0<4*M := by omega
  have hw : 0<w := Nat.div_pos hp hpos
  have he := Nat.div_add_mod p (4*M)
  have hr := Nat.mod_lt p hpos
  change 4*M*w+p%(4*M)=p at he
  have hl := Nat.mul_le_mul_left (4*M) hw
  change 0<w ∧ 4*w*M≤p ∧ p≤8*M*w
  exact ⟨hw,by nlinarith only [he,Nat.zero_le (p%(4*M))],by nlinarith only [he,hr,hl]⟩

/-- For every prescribed slope, even one selected after looking at A,
a definite fraction of the centers missed by its window is three-free. -/
theorem fixed_window {p M : ℕ} [NeZero p] (hM : 0<M) (hp : 4*M≤p)
    (A : Finset ℕ) (b : ZMod p) :
    ∃ W⊆A, (W:Set ℕ).IsAPOfLengthFree (3:ℕ) ∧
      (safe A (window p (p/(4*M))) b).card*Set.IsAPOfLengthFree.maxCard 3 M≤8*M*W.card := by
  let w := p/(4*M)
  obtain ⟨D,hD,hf,hd,_⟩ := Erdos142Ambient.official_extremizer hM (show 0<2 by decide)
  obtain ⟨hw,hlo,hhi⟩ := width_range hM hp
  obtain ⟨W,hW,hfree,h⟩ := fixed_multiplier A _ _ (buffered_confines hD hf hlo) b
  refine ⟨W,hW,hfree,?_⟩
  rw [mask_card hD hM hw hlo,hd] at h
  have hh := h.trans (Nat.mul_le_mul_right W.card hhi)
  apply Nat.le_of_mul_le_mul_right _ hw
  simpa only [w,mul_assoc,mul_comm,mul_left_comm] using hh

theorem clipped_step {p M k H : ℕ} (h : 2*M*H≤p) :
    (2*M-k)*p≤2*M*(p-k*H) := by
  by_cases hk : k≤2*M
  · have hkh : k*H≤p := (Nat.mul_le_mul_right H hk).trans h
    have he := Nat.sub_add_cancel hk
    have he' := Nat.sub_add_cancel hkh
    have hcmp := Nat.mul_le_mul_left k h
    have hl := congrArg (fun a => a*p) he
    have hr := congrArg (fun a => 2*M*a) he'
    nlinarith only [hcmp,hl,hr]
  · simp [Nat.sub_eq_zero_of_le (by omega : 2*M≤k)]

/-- The clipped local degrees retain centers of small incidence even when
a minority of the input supports arbitrarily many progressions. -/
theorem local_degree_window {N M : ℕ} (hM : 0<M) (A : Finset ℕ) (hA : A⊆Icc 1 N) :
    ∃ W⊆A, (W:Set ℕ).IsAPOfLengthFree (3:ℕ) ∧
      (∑ x∈A, (2*M-(centeredSteps A x).card))*Set.IsAPOfLengthFree.maxCard 3 M≤16*M^2*W.card := by
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (4*M+N+1)
  have : Fact p.Prime := ⟨hprime⟩
  let w := p/(4*M)
  obtain ⟨hw,hlo,hhi⟩ := width_range hM (show 4*M≤p by omega)
  obtain ⟨D,hD,hf,hd,_⟩ := Erdos142Ambient.official_extremizer hM (show 0<2 by decide)
  let H := window p w
  obtain ⟨W,hW,hfree,hh⟩ := degree_extraction (show N<p by omega) A hA _ _ (buffered_confines hD hf hlo)
  rw [mask_card hD hM hw hlo,hd] at hh
  refine ⟨W,hW,hfree,?_⟩
  let r := Set.IsAPOfLengthFree.maxCard 3 M
  let low := ∑ x∈A, (2*M-(centeredSteps A x).card)
  let total := ∑ x∈A, (p-(centeredSteps A x).card*H.card)
  change total*(r*w)≤p^2*W.card at hh
  have hwindow := window_card p w
  have hH : 2*M*H.card≤p := (Nat.mul_le_mul_left (2*M) hwindow).trans (by
    change 2*M*(2*w)≤p
    simpa only [w,mul_assoc,mul_comm,mul_left_comm,show (4:ℕ)=2*2 by decide] using hlo)
  have hs : low*p≤2*M*total := by
    dsimp only [low,total]
    rw [sum_mul,mul_sum]
    exact sum_le_sum fun x _ => clipped_step hH
  have hA₁ := Nat.mul_le_mul_right (r*w) hs
  have hA₂ := Nat.mul_le_mul_left (2*M) hh
  change p≤8*M*w at hhi
  have hA₃ := Nat.mul_le_mul_left (2*M*p*W.card) hhi
  have hprod : (low*r)*(p*w)≤(16*M^2*W.card)*(p*w) := by
    nlinarith only [hA₁,hA₂,hA₃]
  exact Nat.le_of_mul_le_mul_right hprod (Nat.mul_pos hprime.pos hw)

theorem interval_cap {N : ℕ} {W : Finset ℕ} (hW : W⊆Icc 1 N)
    (hf : (W:Set ℕ).IsAPOfLengthFree (3:ℕ)) : W.card≤Set.IsAPOfLengthFree.maxCard 3 N := by
  let C := {Finset.card T | (T : Finset ℕ) (_ : T⊆Icc 1 N)
    (_ : (T:Set ℕ).IsAPOfLengthFree (3:ℕ))}
  have hm : W.card∈C := ⟨W,hW,hf,rfl⟩
  apply le_csSup _ hm
  refine ⟨(Icc 1 N).card,?_⟩
  rintro k ⟨T,hT,_,rfl⟩
  exact card_le_card hT

/-- With finitely many directions prescribed simultaneously, all but the
stated number of centers have a progression in every requested window. -/
theorem simultaneous_windows {p N M : ℕ} [NeZero p] (hM : 0<M) (hp : 4*M≤p)
    (A : Finset ℕ) (hA : A⊆Icc 1 N) (B : Finset (ZMod p)) :
    (B.biUnion (safe A (window p (p/(4*M))))).card*Set.IsAPOfLengthFree.maxCard 3 M≤
      B.card*(8*M*Set.IsAPOfLengthFree.maxCard 3 N) := by
  classical
  let C := safe A (window p (p/(4*M)))
  let r := Set.IsAPOfLengthFree.maxCard 3 M
  have per (b : ZMod p) : (C b).card*r≤8*M*Set.IsAPOfLengthFree.maxCard 3 N := by
    obtain ⟨W,hW,hf,hh⟩ := fixed_window hM hp A b
    exact hh.trans (Nat.mul_le_mul_left _ (interval_cap (hW.trans hA) hf))
  calc
    _ ≤ (∑ b∈B, (C b).card)*r := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ b∈B, ((C b).card*r) := sum_mul ..
    _ ≤ ∑ _b∈B, (8*M*Set.IsAPOfLengthFree.maxCard 3 N) := sum_le_sum fun b _ => per b
    _ = _ := by simp

end LTS142.Coverage
