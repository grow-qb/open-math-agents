import StepFibers

namespace Erdos142Ambient
open Finset

/-- Ordinary increasing four-term progressions with positive integer step. -/
def FourFree (S : Finset ℕ) : Prop :=
  ∀ x d, 0<d → x∈S → x+d∈S → x+2*d∈S → x+3*d∉S

theorem frame_vertex_mem {S : Finset ℕ} {x d : ℕ} (hx : x∈starts S d) (i : Fin 3) :
    x+i.val*d∈S := by
  obtain ⟨h₀,h₁,h₂⟩ := mem_filter.mp hx
  have hi := i.isLt
  rcases (show i.val=0 ∨ i.val=1 ∨ i.val=2 by omega) with h|h|h <;> simp_all

/-- Two triples of the same step in a four-free set cannot share a vertex
unless their starting point and the vertex label both coincide. -/
theorem same_step_matching {S : Finset ℕ} (hS : FourFree S) {x y d : ℕ} (hd : 0<d)
    (hx : x∈starts S d) (hy : y∈starts S d) (i j : Fin 3)
    (h : x+i.val*d=y+j.val*d) : x=y ∧ i=j := by
  obtain ⟨hx₀,hx₁,hx₂⟩ := mem_filter.mp hx
  obtain ⟨hy₀,hy₁,hy₂⟩ := mem_filter.mp hy
  have hx₃ := hS x d hd hx₀ hx₁ hx₂
  have hy₃ := hS y d hd hy₀ hy₁ hy₂
  have hi := i.isLt
  have hj := j.isLt
  have hne (x y : ℕ) (hx : x∉S) (hy : y∈S) : x≠y := fun he => hx (he ▸ hy)
  have h₁ := hne _ _ hx₃ hy₁
  have h₂ := hne _ _ hx₃ hy₂
  have h₃ := hne _ _ hy₃ hx₁
  have h₄ := hne _ _ hy₃ hx₂
  rcases (show i.val=0 ∨ i.val=1 ∨ i.val=2 by omega) with he|he|he <;>
    rcases (show j.val=0 ∨ j.val=1 ∨ j.val=2 by omega) with hf|hf|hf <;>
    simp only [he,hf,zero_mul,one_mul,add_zero] at h <;>
    exact ⟨by omega,Fin.ext (by omega)⟩

theorem three_mul_starts_le {S : Finset ℕ} (hS : FourFree S) {d : ℕ} (hd : 0<d) :
    3*(starts S d).card≤S.card := by
  have hh : ((starts S d) ×ˢ (univ : Finset (Fin 3))).card≤S.card := by
    apply card_le_card_of_injOn (fun t : ℕ×Fin 3 => t.1+t.2.val*d)
    · intro t ht
      exact frame_vertex_mem (mem_product.mp ht).1 _
    · intro t ht u hu he
      obtain ⟨hl,hr⟩ := same_step_matching hS hd (mem_product.mp ht).1 (mem_product.mp hu).1 t.2 u.2 he
      exact Prod.ext hl hr
  simpa [mul_comm] using hh

end Erdos142Ambient
