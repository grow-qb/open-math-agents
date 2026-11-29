import BoundaryFastCertificate
import TraceRange1To12
import TraceRange13To24
import TraceRange25To36
import TraceRange37To47
import TraceRange48To53

namespace LTS142.Boundary
open Finset

def Saturated (n : ℕ) (A : ℕ → Prop) :=
  Between A (some n) ∧ NoThree A ∧ ∀ x<n, Protected A x

theorem options_complete {A : ℕ → Prop} {x : ℕ} {s : List ℕ} (h : s∈options x) (hs : Holds A s) :
    Protected A x := by
  rcases List.mem_append.mp h with h|h
  · rcases List.mem_append.mp h with h|h
    · have e : s=[x] := by simpa using h
      subst s; exact Or.inl (hs x (by simp))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      have hj' := List.mem_range.mp hj
      exact Or.inr (Or.inl ⟨j+1,by omega,by omega,hs _ (by simp),hs _ (by simp),hs _ (by simp)⟩)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have hj' := List.mem_range.mp hj
    exact Or.inr (Or.inr ⟨j+1,by omega,by omega,hs _ (by simp),hs _ (by simp),hs _ (by simp)⟩)

def goodTrace (n : ℕ) (s : List ℕ) : Bool :=
  (s.all fun u => decide (u<n)) && (!containsThree s) &&
    (List.range n).all fun x => (options x).any fun t => t.all fun y => s.contains y

set_option maxRecDepth 16000 in
theorem catalog_valid : ∀ n : Fin 54, (boundaryCatalog n.val).all (goodTrace n.val)=true := by decide

theorem trace_sound {n : ℕ} {s : List ℕ} (h : goodTrace n s=true) : Saturated n (·∈s) := by
  obtain ⟨hh,covered⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hbox,hclean⟩ := Bool.and_eq_true_iff.mp hh
  refine ⟨fun u hu => of_decide_eq_true (List.all_eq_true.mp hbox u hu),?_,?_⟩
  · intro a d hd ha hb hc
    have bad : containsThree s=true := List.any_eq_true.mpr ⟨a,ha,List.any_eq_true.mpr
      ⟨a+d,hb,Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),by
        rw [show a+d+(a+d-a)=a+2*d by omega]; simpa using hc⟩⟩⟩
    simp [bad] at hclean
  · intro x hx
    obtain ⟨t,ht,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp covered x (List.mem_range.mpr hx))
    exact options_complete ht (fun y hy => by simpa using List.all_eq_true.mp h y hy)

theorem saturated_bounded {n : ℕ} {A : ℕ → Prop} (h : Saturated n A) : n≤53 := by
  obtain ⟨x,hx,hh⟩ := boundary_open h.2.1
  by_contra! hn; exact hh (h.2.2 x (by omega))

/-- Complete classification, including reflections. A set in a nonempty
interval is three-free and inclusion-maximal four-free precisely at the
twelve traces in the catalog. The bounded branch proofs and positive
witnesses are both verified by the kernel. -/
theorem all_traces {n : ℕ} (hn : 0<n) {A : ℕ → Prop} :
    Saturated n A ↔ n≤53 ∧ ∃ s∈boundaryCatalog n, ∀ x, A x ↔ x∈s := by
  constructor
  · intro h; have hu := saturated_bounded h
    refine ⟨hu,?_⟩
    obtain ⟨hb,hf,hp⟩ := h
    by_cases h1 : n≤12
    · exact lengths_1_12 hn h1 hf hb hp
    by_cases h2 : n≤24
    · exact lengths_13_24 (by omega) h2 hf hb hp
    by_cases h3 : n≤36
    · exact lengths_25_36 (by omega) h3 hf hb hp
    by_cases h4 : n≤47
    · exact lengths_37_47 (by omega) h4 hf hb hp
    exact lengths_48_53 (by omega) hu hf hb hp
  · rintro ⟨hu,s,hs,he⟩
    have eq : A=(fun x => x∈s) := funext (fun x => propext (he x))
    rw [eq]
    exact trace_sound (List.all_eq_true.mp (catalog_valid ⟨n,by omega⟩) s hs)

end LTS142.Boundary
