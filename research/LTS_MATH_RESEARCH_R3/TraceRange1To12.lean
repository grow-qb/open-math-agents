import BoundaryList

namespace LTS142.Boundary

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option Elab.async false

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 1)) (hp : ∀ x<1, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 1, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case1node0 : ¬Holds A [0] := by
  intro hs
  exact avoid [0] (by decide) (maximal_trace hf hb hs (by decide))

private theorem case1node1 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case1node0 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified1 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 1))
    (hp : ∀ x<1, Protected A x) : ∃ s∈boundaryCatalog 1, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case1node1 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 2)) (hp : ∀ x<2, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 2, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case2node0 : ¬Holds A [0,1] := by
  intro hs
  exact avoid [0,1] (by decide) (maximal_trace hf hb hs (by decide))

private theorem case2node1 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case2node0 hf hb hp avoid) (no_children A))
    [(0,0),(3,1)] (by decide)

private theorem case2node2 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case2node1 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified2 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 2))
    (hp : ∀ x<2, Protected A x) : ∃ s∈boundaryCatalog 2, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case2node2 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 3)) (hp : ∀ x<3, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 3, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case3node0 : ¬Holds A [0,1] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (no_children A)
    [(0,2),(4,1),(6,1),(3,1)] (by decide)

private theorem case3node1 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case3node0 hf hb hp avoid) (no_children A))
    [(0,0),(3,1)] (by decide)

private theorem case3node2 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case3node1 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified3 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 3))
    (hp : ∀ x<3, Protected A x) : ∃ s∈boundaryCatalog 3, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case3node2 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 4)) (hp : ∀ x<4, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 4, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case4node0 : ¬Holds A [0,1,3] := by
  intro hs
  exact avoid [0,1,3] (by decide) (maximal_trace hf hb hs (by decide))

private theorem case4node1 : ¬Holds A [0,2,3] := by
  intro hs
  exact avoid [0,2,3] (by decide) (maximal_trace hf hb hs (by decide))

private theorem case4node2 : ¬Holds A [0,3] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case4node0 hf hb hp avoid) (add_child (case4node1 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case4node3 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case4node2 hf hb hp avoid) (no_children A))
    [(0,0),(5,1),(7,1),(9,1),(4,1)] (by decide)

private theorem case4node4 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case4node3 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified4 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 4))
    (hp : ∀ x<4, Protected A x) : ∃ s∈boundaryCatalog 4, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case4node4 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 5)) (hp : ∀ x<5, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 5, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case5node0 : ¬Holds A [0,1,3,4] := by
  intro hs
  exact avoid [0,1,3,4] (by decide) (maximal_trace hf hb hs (by decide))

private theorem case5node1 : ¬Holds A [0,3,4] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case5node0 hf hb hp avoid) (no_children A))
    [(0,0),(2,2)] (by decide)

private theorem case5node2 : ¬Holds A [0,3] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case5node1 hf hb hp avoid) (no_children A))
    [(0,0),(6,1),(8,1),(10,1),(12,1),(5,1),(6,1)] (by decide)

private theorem case5node3 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case5node2 hf hb hp avoid) (no_children A))
    [(0,0),(5,1),(7,1),(9,1),(0,2)] (by decide)

private theorem case5node4 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case5node3 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified5 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 5))
    (hp : ∀ x<5, Protected A x) : ∃ s∈boundaryCatalog 5, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case5node4 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 6)) (hp : ∀ x<6, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 6, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case6node0 : ¬Holds A [0,2,3,5] := by
  intro hs
  exact avoid [0,2,3,5] (by decide) (maximal_trace hf hb hs (by decide))

private theorem case6node1 : ¬Holds A [0,3,5] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case6node0 hf hb hp avoid) (no_children A))
    [(1,3),(0,0)] (by decide)

private theorem case6node2 : ¬Holds A [0,3] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case6node1 hf hb hp avoid) (no_children A))
    [(0,0),(7,1),(9,1),(11,1),(13,1),(15,1),(6,1),(7,1)] (by decide)

private theorem case6node3 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case6node2 hf hb hp avoid) (no_children A))
    [(0,0),(0,3),(7,1),(9,1),(0,2)] (by decide)

private theorem case6node4 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case6node3 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified6 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 6))
    (hp : ∀ x<6, Protected A x) : ∃ s∈boundaryCatalog 6, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case6node4 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 7)) (hp : ∀ x<7, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 7, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case7node0 : ¬Holds A [0,3] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(8,1),(10,1),(12,1),(14,1),(16,1),(18,1),(7,1),(8,1),(9,1)] (by decide)

private theorem case7node1 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case7node0 hf hb hp avoid) (no_children A))
    [(0,0),(0,3),(7,1),(9,1),(0,2)] (by decide)

private theorem case7node2 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case7node1 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified7 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 7))
    (hp : ∀ x<7, Protected A x) : ∃ s∈boundaryCatalog 7, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case7node2 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 8)) (hp : ∀ x<8, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 8, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case8node0 : ¬Holds A [0,1,7] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (no_children A)
    [(1,4),(5,2),(8,1),(10,1),(12,1),(0,2),(0,2)] (by decide)

private theorem case8node1 : ¬Holds A [0,2,3,7] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (no_children A)
    [(2,2),(5,2),(8,1),(10,1),(12,1),(3,3),(0,4)] (by decide)

private theorem case8node2 : ¬Holds A [0,7] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case8node0 hf hb hp avoid) (add_child (case8node1 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case8node3 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case8node2 hf hb hp avoid) (no_children A))
    [(0,0),(9,1),(11,1),(13,1),(15,1),(17,1),(19,1),(21,1),(8,1),(9,1),(10,1)] (by decide)

private theorem case8node4 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case8node3 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified8 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 8))
    (hp : ∀ x<8, Protected A x) : ∃ s∈boundaryCatalog 8, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case8node4 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 9)) (hp : ∀ x<9, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 9, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case9node0 : ¬Holds A [0,2,6,8] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (no_children A)
    [(0,2),(0,4)] (by decide)

private theorem case9node1 : ¬Holds A [0,8] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case9node0 hf hb hp avoid) (no_children A))
    [(0,5),(0,4),(0,0),(10,1),(12,1),(2,4),(0,0)] (by decide)

private theorem case9node2 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case9node1 hf hb hp avoid) (no_children A))
    [(0,0),(10,1),(12,1),(14,1),(16,1),(18,1),(20,1),(22,1),(24,1),(9,1),(10,1),(11,1),(12,1)] (by decide)

private theorem case9node3 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case9node2 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified9 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 9))
    (hp : ∀ x<9, Protected A x) : ∃ s∈boundaryCatalog 9, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case9node3 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 10)) (hp : ∀ x<10, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 10, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case10node0 : ¬Holds A [0,1,4,9] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (no_children A)
    [(1,5),(1,4),(1,4),(11,1),(13,1),(15,1),(0,4),(1,4)] (by decide)

private theorem case10node1 : ¬Holds A [0,1,9] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case10node0 hf hb hp avoid) (no_children A))
    [(0,0),(1,3),(0,2),(10,1),(12,1),(0,2),(0,2)] (by decide)

private theorem case10node2 : ¬Holds A [0,2,3,5,9] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (no_children A)
    [(2,4),(10,1),(12,1),(14,1),(16,1),(18,1),(20,1),(22,1),(24,1),(5,2),(10,1),(11,1),(12,1)] (by decide)

private theorem case10node3 : ¬Holds A [0,2,3,9] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case10node2 hf hb hp avoid) (no_children A))
    [(2,2),(0,4),(0,4),(10,1),(12,1),(0,0),(0,4)] (by decide)

private theorem case10node4 : ¬Holds A [0,9] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case10node1 hf hb hp avoid) (add_child (case10node3 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case10node5 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (add_child (case10node4 hf hb hp avoid) (no_children A))
    [(0,0),(11,1),(13,1),(15,1),(17,1),(19,1),(21,1),(23,1),(25,1),(27,1),(10,1),(11,1),(12,1),(13,1)] (by decide)

private theorem case10node6 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case10node5 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified10 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 10))
    (hp : ∀ x<10, Protected A x) : ∃ s∈boundaryCatalog 10, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case10node6 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 11)) (hp : ∀ x<11, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 11, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case11node0 : ¬Holds A [0,1,3,7,9,10] := by
  intro hs
  exact avoid [0,1,3,7,9,10] (by decide) (maximal_trace hf hb hs (by decide))

private theorem case11node1 : ¬Holds A [0,1,3,9,10] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case11node0 hf hb hp avoid) (no_children A))
    [(1,3),(0,4),(0,0),(11,1),(13,1),(15,1),(0,4),(0,0)] (by decide)

private theorem case11node2 : ¬Holds A [0,1,3,10] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case11node1 hf hb hp avoid) (no_children A))
    [(0,4),(1,3),(0,5),(12,1),(14,1),(16,1),(18,1),(3,2),(0,2),(0,0)] (by decide)

private theorem case11node3 : ¬Holds A [0,1,6,9,10] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (no_children A)
    [(1,5),(1,4),(0,4),(11,1),(13,1),(15,1),(0,4),(0,4)] (by decide)

private theorem case11node4 : ¬Holds A [0,1,10] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case11node2 hf hb hp avoid) (add_child (case11node3 hf hb hp avoid) (no_children A)))
    [(0,0),(0,2),(0,6),(1,0),(0,2)] (by decide)

private theorem case11node5 : ¬Holds A [0,2,3,10] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (no_children A)
    [(2,2),(0,4),(6,3),(0,2),(12,1),(0,6),(0,4)] (by decide)

private theorem case11node6 : ¬Holds A [0,10] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case11node4 hf hb hp avoid) (add_child (case11node5 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case11node7 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case11node6 hf hb hp avoid) (no_children A))
    [(0,0),(12,1),(14,1),(16,1),(18,1),(20,1),(22,1),(24,1),(26,1),(28,1),(30,1),(11,1),(12,1),(13,1),(14,1),(15,1)] (by decide)

private theorem case11node8 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case11node7 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified11 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 11))
    (hp : ∀ x<11, Protected A x) : ∃ s∈boundaryCatalog 11, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case11node8 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 12)) (hp : ∀ x<12, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 12, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case12node0 : ¬Holds A [0,1,5,11] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (no_children A)
    [(0,2),(3,2),(4,2),(1,3)] (by decide)

private theorem case12node1 : ¬Holds A [0,1,11] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case12node0 hf hb hp avoid) (no_children A))
    [(0,0),(1,4),(7,3),(0,2),(13,1),(15,1),(0,4),(3,5)] (by decide)

private theorem case12node2 : ¬Holds A [0,2,3,5,11] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (no_children A)
    [(0,6),(12,1),(14,1),(16,1),(18,1),(20,1),(22,1),(24,1),(26,1),(28,1),(30,1),(2,4),(12,1),(13,1),(14,1),(15,1)] (by decide)

private theorem case12node3 : ¬Holds A [0,2,3,11] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case12node2 hf hb hp avoid) (no_children A))
    [(2,2),(0,4),(0,4),(0,2),(12,1),(0,0),(0,4)] (by decide)

private theorem case12node4 : ¬Holds A [0,11] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case12node1 hf hb hp avoid) (add_child (case12node3 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case12node5 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (add_child (case12node4 hf hb hp avoid) (no_children A))
    [(0,0),(13,1),(15,1),(17,1),(19,1),(21,1),(23,1),(25,1),(27,1),(29,1),(31,1),(33,1),(12,1),(13,1),(14,1),(15,1),(16,1)] (by decide)

private theorem case12node6 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case12node5 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified12 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 12))
    (hp : ∀ x<12, Protected A x) : ∃ s∈boundaryCatalog 12, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case12node6 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

theorem lengths_1_12 {A : ℕ → Prop} {n : ℕ} (hl : 1≤n) (hu : n≤12)
    (hf : NoThree A) (hb : Between A (some n)) (hp : ∀ x<n, Protected A x) :
    ∃ s∈boundaryCatalog n, ∀ x, A x ↔ x∈s := by
  interval_cases n
  · exact certified1 hf hb hp
  · exact certified2 hf hb hp
  · exact certified3 hf hb hp
  · exact certified4 hf hb hp
  · exact certified5 hf hb hp
  · exact certified6 hf hb hp
  · exact certified7 hf hb hp
  · exact certified8 hf hb hp
  · exact certified9 hf hb hp
  · exact certified10 hf hb hp
  · exact certified11 hf hb hp
  · exact certified12 hf hb hp
end LTS142.Boundary
