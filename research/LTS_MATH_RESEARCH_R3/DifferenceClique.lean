import LocalMidpointBasis
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace LTS142.Rectangles
open Finset SimpleGraph LTS142.Rulers

def ThreeFree (S : Finset ℤ) : Prop :=
  ∀ x d : ℤ, x∈S → x+d∈S → x+2*d∈S → d=0

def AlphaBound (A : Finset ℤ) (b : ℕ) : Prop :=
  ∀ C⊆A, ThreeFree C → C.card≤b

/-- A complete block of differences inside one translate of a four-free
set is itself three-free. Translating the block places it inside A. -/
theorem complete_differences {A T : Finset ℤ} {s : ℤ} (hf : NoFour (·∈A))
    (good : ∀ u∈T, ∀ v∈T, s+u-v∈A) : ThreeFree T := by
  intro x d ha hb hc
  have h0 := good x ha (x+d) hb
  have h1 := good x ha x ha
  have h2 := good (x+d) hb x ha
  have h3 := good (x+2*d) hc x ha
  apply hf (s-d) d
  intro i; fin_cases i
  · convert h0 using 1 <;> simp <;> ring
  · convert h1 using 1 <;> simp <;> ring
  · convert h2 using 1 <;> simp <;> ring
  · convert h3 using 1 <;> simp <;> ring

theorem clique_extract {A T : Finset ℤ} {s : ℤ} {b : ℕ} (hf : NoFour (·∈A)) (hα : AlphaBound A b)
    (good : ∀ u∈T, ∀ v∈T, s+u-v∈A) : T.card≤b := by
  classical
  obtain ht|⟨v,hv⟩ := T.eq_empty_or_nonempty
  · simp [ht]
  let C := T.image (fun u => s+u-v)
  have cap := hα C (by
    intro y hy; obtain ⟨u,hu,rfl⟩ := mem_image.mp hy; exact good u hu v hv) (by
    intro x d ha hb hc
    obtain ⟨u,hu,eu⟩ := mem_image.mp ha
    obtain ⟨w,hw,ew⟩ := mem_image.mp hb
    obtain ⟨z,hz,ez⟩ := mem_image.mp hc
    apply complete_differences hf good u d hu
    · rwa [show u+d=w by omega]
    · rwa [show u+2*d=z by omega])
  have size : C.card=T.card := card_image_of_injective _ (fun _ _ h => by omega)
  rwa [size] at cap

def diffGraph (A T : Finset ℤ) (s : ℤ) : SimpleGraph (↑T) where
  Adj u v := u≠v ∧ s+u.val-v.val∈A ∧ s+v.val-u.val∈A
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem difference_clique_free {A T : Finset ℤ} {s : ℤ} {b : ℕ} (hs : s∈A)
    (hf : NoFour (·∈A)) (hα : AlphaBound A b) : (diffGraph A T s).CliqueFree (b+1) := by
  classical
  intro D hc
  let W := D.image (fun u : ↑T => u.val)
  have bound : W.card≤b := by
    apply clique_extract hf hα (s:=s)
    intro u hu v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    by_cases e : i=j
    · subst j; simpa using hs
    · exact (hc.1 hi hj e).2.1
  have size : W.card=D.card := card_image_of_injective _ Subtype.val_injective
  have he := hc.2
  omega

/-- Turán's inequality in terms of all ordered nonedges, including the
diagonal pairs. This form is convenient for a weighted sum over fibers. -/
theorem turan_nonedge {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {b : ℕ}
    (hb : 0<b) (hc : G.CliqueFree (b+1)) :
    (Fintype.card V)^2≤b*((univ:Finset (V×V)).filter (fun z => ¬G.Adj z.1 z.2)).card := by
  classical
  let n := Fintype.card V
  have h := hc.card_edgeFinset_le
  change G.edgeFinset.card≤(n^2-(n%b)^2)*(b-1)/(2*b)+(n%b).choose 2 at h
  rw [←card_edgeFinset_turanGraph] at h
  have bound := (Nat.mul_le_mul_left (2*b) h).trans (mul_card_edgeFinset_turanGraph_le (n:=n) (r:=b))
  have degrees := G.two_mul_card_edgeFinset
  have total := (univ:Finset (V×V)).card_filter_add_card_filter_not (p:=fun z => G.Adj z.1 z.2)
  rw [card_univ,Fintype.card_prod,←pow_two] at total
  change _+_=n^2 at total
  have bd : (b-1)+1=b := by omega
  have mul := congrArg (fun k => k*n^2) bd
  have comp := congrArg (b*·) total
  have deg := congrArg (b*·) degrees
  dsimp only at mul comp deg
  nlinarith only [mul,comp,deg,bound]

end LTS142.Rectangles
