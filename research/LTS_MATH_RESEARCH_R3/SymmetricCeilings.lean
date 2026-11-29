import SparseAlphabet

namespace LTS142.DigitCeiling
open Finset

def Symmetric {p n : ℕ} (A : Finset (Fin n → ZMod p)) : Prop :=
  ∀ w∈A, ∀ e : Equiv.Perm (Fin n), w ∘ e∈A

theorem perm_of_counts {p n : ℕ} [NeZero p] (v w : Fin n → ZMod p)
    (eq : ∀ z, tally v z=tally w z) : ∃ e : Equiv.Perm (Fin n), w ∘ e=v := by
  classical
  have fiber (u : Fin n → ZMod p) (z : ZMod p) :
      Fintype.card {i // u i=z}=tally u z := by
    simp [Fintype.card_subtype,tally]
  let e (z : ZMod p) : {i // v i=z} ≃ {j // w j=z} :=
    Fintype.equivOfCardEq (by rw [fiber,fiber,eq])
  exact ⟨Equiv.ofFiberEquiv e,funext (Equiv.ofFiberEquiv_map e)⟩

theorem orbit_member {p n : ℕ} [NeZero p] {A : Finset (Fin n → ZMod p)}
    (sym : Symmetric A) {w} (hw : w∈A) : typeSet (n:=n) (tally w)⊆(A:Set _) := by
  intro v hv
  obtain ⟨e,he⟩ := perm_of_counts v w (fun z => (tally_eq_count v z).trans (hv z))
  exact he ▸ sym w hw e

/-- Arbitrary unions of coordinate-permutation orbits are permitted here. -/
theorem uniform_symmetric_bound {p k h : ℕ} [Fact p.Prime] (hh : 0<h)
    (force : ∀ D : Finset (ZMod p), h<D.card → Persistent k D) :
    ∃ M : ℕ, ∀ n (A : Finset (Fin n → ZMod p)), Symmetric A →
      (A:Set (Fin n → ZMod p)).IsAPOfLengthFree k → A.card≤(p+1)^h*h^n*(n+1)^(M*p) := by
  classical
  let m (D : Finset (ZMod p)) := if hd : h<D.card then (force D hd).choose else 0
  let M := ∑ D : Finset (ZMod p), m D
  refine ⟨M,?_⟩
  intro n A sym free
  apply (sparse_alphabet_bound (M:=M) hh A ?_).trans_eq (by simp [ZMod.card])
  intro w hw
  let D := univ.filter (fun z => M≤tally w z)
  change D.card≤h
  by_contra! large
  have fit (z : ZMod p) (hz : z∈D) : (force D large).choose≤tally w z := by
    have bound : m D≤M := single_le_sum (s:=univ) (fun z _ => Nat.zero_le (m z)) (mem_univ D)
    rw [show m D=(force D large).choose by simp [m,large]] at bound
    exact bound.trans (mem_filter.mp hz).2
  have obstruct := (force D large).choose_spec n (tally w) fit (by simpa using tally_total w)
  exact obstruct (fun t ht hp => free t (ht.trans (orbit_member sym hw)) hp)

theorem symmetric_three_upper {p : ℕ} [Fact p.Prime] (hp : 3≤p) :
    ∃ M : ℕ, ∀ n (A : Finset (Fin n → ZMod p)), Symmetric A →
      (A:Set (Fin n → ZMod p)).IsAPOfLengthFree 3 → A.card≤(p+1)^((p+1)/2)*((p+1)/2)^n*(n+1)^(M*p) := by
  apply uniform_symmetric_bound (by omega)
  intro D hd; apply persistent_three hp
  have h := D.card_add_card_compl; rw [ZMod.card] at h; omega

theorem symmetric_four_upper {p : ℕ} [Fact p.Prime] (hp : 4≤p) :
    ∃ M : ℕ, ∀ n (A : Finset (Fin n → ZMod p)), Symmetric A →
      (A:Set (Fin n → ZMod p)).IsAPOfLengthFree 4 → A.card≤(p+1)^((3*p+1)/4)*((3*p+1)/4)^n*(n+1)^(M*p) := by
  apply uniform_symmetric_bound (by omega)
  intro D hd; apply persistent_four hp
  have h := D.card_add_card_compl; rw [ZMod.card] at h; omega

end LTS142.DigitCeiling
