import BoundaryClassification

namespace LTS142.Boundary

/-- A finite three-free set protecting each of the first 53 coordinates. -/
def firstWitness : List ℕ :=
  [0,2,3,5,9,11,12,14,27,29,30,32,36,38,39,41,84,85,87,88,99,102,123,125,126,128,152]

set_option maxRecDepth 32768 in
theorem sharp_trace : containsThree firstWitness=false ∧
    (List.range 53).all (fun x => (options x).any fun t => t.all fun y => firstWitness.contains y)=true :=
  by decide

theorem sharp_boundary : (∀ A : ℕ → Prop, NoThree A → ∃ x≤53, ¬Protected A x) ∧
    ∃ A : ℕ → Prop, NoThree A ∧ ∀ x<53, Protected A x := by
  refine ⟨fun _ => boundary_open,fun x => x∈firstWitness,?_,?_⟩
  · intro a d hd ha hb hc
    have bad : containsThree firstWitness=true := List.any_eq_true.mpr ⟨a,ha,List.any_eq_true.mpr
      ⟨a+d,hb,Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),by
        rw [show a+d+(a+d-a)=a+2*d by omega]; simpa using hc⟩⟩⟩
    have := sharp_trace.1
    simp_all
  · intro x hx
    obtain ⟨t,ht,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp sharp_trace.2 x (List.mem_range.mpr hx))
    exact options_complete ht (fun y hy => by simpa using List.all_eq_true.mp h y hy)

end LTS142.Boundary
