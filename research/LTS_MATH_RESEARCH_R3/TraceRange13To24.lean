import BoundaryList

namespace LTS142.Boundary

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option Elab.async false

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 13)) (hp : ∀ x<13, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 13, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case13node0 : ¬Holds A [0,1,3,7,9,10,12] := by
  intro hs
  exact avoid [0,1,3,7,9,10,12] (by decide) (maximal_trace hf hb hs (by decide))

private theorem case13node1 : ¬Holds A [0,1,3,7,9,12] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case13node0 hf hb hp avoid) (no_children A))
    [(1,4),(5,2),(0,2),(0,0),(7,2),(0,2),(0,2)] (by decide)

private theorem case13node2 : ¬Holds A [0,1,3,9,12] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case13node1 hf hb hp avoid) (no_children A))
    [(1,3),(0,4),(0,0),(0,2),(13,1),(15,1),(0,4),(0,0)] (by decide)

private theorem case13node3 : ¬Holds A [0,1,3,12] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case13node2 hf hb hp avoid) (no_children A))
    [(0,4),(1,3),(8,3),(0,0),(14,1),(16,1),(18,1),(3,2),(0,2),(0,0)] (by decide)

private theorem case13node4 : ¬Holds A [0,1,3,4,12] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (no_children A)
    [(3,2),(0,4),(1,4),(0,2),(13,1),(15,1),(0,4),(1,4)] (by decide)

private theorem case13node5 : ¬Holds A [0,1,12] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case13node3 hf hb hp avoid) (add_child (case13node4 hf hb hp avoid) (no_children A)))
    [(0,2),(1,0),(0,7),(0,0)] (by decide)

private theorem case13node6 : ¬Holds A [0,2,3,5,9,11,12] := by
  intro hs
  exact avoid [0,2,3,5,9,11,12] (by decide) (maximal_trace hf hb hs (by decide))

private theorem case13node7 : ¬Holds A [0,2,3,5,9,12] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case13node6 hf hb hp avoid) (no_children A))
    [(2,4),(3,3),(0,4),(14,1),(16,1),(18,1),(20,1),(22,1),(24,1),(5,2),(2,2),(0,0),(2,2)] (by decide)

private theorem case13node8 : ¬Holds A [0,2,3,8,9,12] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (no_children A)
    [(7,2),(0,4),(2,4),(13,1),(15,1),(17,1),(19,1),(21,1),(0,4),(2,4),(0,2)] (by decide)

private theorem case13node9 : ¬Holds A [0,2,3,9,12] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case13node7 hf hb hp avoid) (add_child (case13node8 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case13node10 : ¬Holds A [0,2,3,12] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case13node9 hf hb hp avoid) (no_children A))
    [(0,4),(3,3),(2,2),(0,0),(14,1),(16,1),(18,1),(2,2),(2,2),(0,0)] (by decide)

private theorem case13node11 : ¬Holds A [0,12] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case13node5 hf hb hp avoid) (add_child (case13node10 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case13node12 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (add_child (case13node11 hf hb hp avoid) (no_children A))
    [(0,0),(14,1),(16,1),(18,1),(20,1),(22,1),(24,1),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(13,1),(14,1),(15,1),(16,1),(17,1),(18,1)] (by decide)

private theorem case13node13 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case13node12 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified13 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 13))
    (hp : ∀ x<13, Protected A x) : ∃ s∈boundaryCatalog 13, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case13node13 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 14)) (hp : ∀ x<14, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 14, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case14node0 : ¬Holds A [0,1,3,4,9,10,12,13] := by
  intro hs
  exact avoid [0,1,3,4,9,10,12,13] (by decide) (maximal_trace hf hb hs (by decide))

private theorem case14node1 : ¬Holds A [0,1,4,9,10,12,13] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case14node0 hf hb hp avoid) (no_children A))
    [(0,2),(0,0),(6,4),(0,0)] (by decide)

private theorem case14node2 : ¬Holds A [0,1,4,9,10,13] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (add_child (case14node1 hf hb hp avoid) (no_children A))
    [(9,2),(0,0),(15,1),(17,1),(19,1),(21,1),(23,1),(25,1),(27,1),(29,1),(31,1),(33,1),(0,0),(1,4),(14,1),(15,1),(16,1)] (by decide)

private theorem case14node3 : ¬Holds A [0,1,4,10,13] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case14node2 hf hb hp avoid) (no_children A))
    [(0,6),(1,4),(1,4),(0,2),(0,0),(15,1),(0,4),(1,4)] (by decide)

private theorem case14node4 : ¬Holds A [0,1,10,13] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case14node3 hf hb hp avoid) (no_children A))
    [(0,0),(1,3),(0,2),(7,4),(8,3),(0,2),(0,2)] (by decide)

private theorem case14node5 : ¬Holds A [0,1,13] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case14node4 hf hb hp avoid) (no_children A))
    [(0,0),(11,2),(14,1),(16,1),(18,1),(20,1),(22,1),(24,1),(26,1),(28,1),(30,1),(9,3),(0,7),(1,4),(14,1),(15,1)] (by decide)

private theorem case14node6 : ¬Holds A [0,2,3,5,13] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,3),(2,2),(5,5),(14,1),(16,1),(18,1),(2,2),(2,2),(5,5)] (by decide)

private theorem case14node7 : ¬Holds A [0,2,3,13] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case14node6 hf hb hp avoid) (no_children A))
    [(2,2),(0,4),(0,4),(0,2),(3,6),(0,0),(0,4)] (by decide)

private theorem case14node8 : ¬Holds A [0,13] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case14node5 hf hb hp avoid) (add_child (case14node7 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case14node9 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (add_child (case14node8 hf hb hp avoid) (no_children A))
    [(0,0),(15,1),(17,1),(19,1),(21,1),(23,1),(25,1),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(14,1),(15,1),(16,1),(17,1),(18,1),(19,1)] (by decide)

private theorem case14node10 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case14node9 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified14 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 14))
    (hp : ∀ x<14, Protected A x) : ∃ s∈boundaryCatalog 14, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case14node10 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 15)) (hp : ∀ x<15, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 15, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case15node0 : ¬Holds A [0,1,3,9,13,14] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (no_children A)
    [(4,6),(1,3),(0,2),(7,4),(12,2),(0,2),(0,2)] (by decide)

private theorem case15node1 : ¬Holds A [0,1,3,14] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case15node0 hf hb hp avoid) (no_children A))
    [(1,3),(0,4),(0,8),(0,2),(0,0),(15,1),(0,4),(0,8)] (by decide)

private theorem case15node2 : ¬Holds A [0,1,6,9,14] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (no_children A)
    [(0,2),(0,4),(4,6),(0,4)] (by decide)

private theorem case15node3 : ¬Holds A [0,1,14] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case15node1 hf hb hp avoid) (add_child (case15node2 hf hb hp avoid) (no_children A)))
    [(0,0),(0,2),(0,8),(1,0),(0,2)] (by decide)

private theorem case15node4 : ¬Holds A [0,2,3,5,9,11,12,14] := by
  intro hs
  exact avoid [0,2,3,5,9,11,12,14] (by decide) (maximal_trace hf hb hs (by decide))

private theorem case15node5 : ¬Holds A [0,2,3,5,9,11,14] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case15node4 hf hb hp avoid) (no_children A))
    [(9,2),(0,0),(2,4),(16,1),(18,1),(20,1),(22,1),(24,1),(26,1),(28,1),(30,1),(2,4),(0,4),(2,2),(0,4),(15,1)] (by decide)

private theorem case15node6 : ¬Holds A [0,2,3,5,11,14] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case15node5 hf hb hp avoid) (no_children A))
    [(3,3),(0,4),(0,0),(2,2),(15,1),(17,1),(19,1),(21,1),(0,4),(0,0),(0,2)] (by decide)

private theorem case15node7 : ¬Holds A [0,2,3,5,14] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case15node6 hf hb hp avoid) (no_children A))
    [(2,4),(3,3),(10,3),(0,0),(16,1),(18,1),(20,1),(22,1),(24,1),(5,2),(2,2),(0,0),(2,2)] (by decide)

private theorem case15node8 : ¬Holds A [0,2,3,14] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case15node7 hf hb hp avoid) (no_children A))
    [(2,2),(0,4),(0,4),(0,2),(2,7),(0,0),(0,4)] (by decide)

private theorem case15node9 : ¬Holds A [0,14] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case15node3 hf hb hp avoid) (add_child (case15node8 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case15node10 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (add_child (case15node9 hf hb hp avoid) (no_children A))
    [(0,0),(16,1),(18,1),(20,1),(22,1),(24,1),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(15,1),(16,1),(17,1),(18,1),(19,1),(20,1),(21,1)] (by decide)

private theorem case15node11 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case15node10 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified15 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 15))
    (hp : ∀ x<15, Protected A x) : ∃ s∈boundaryCatalog 15, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case15node11 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 16)) (hp : ∀ x<16, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 16, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case16node0 : ¬Holds A [0,1,4,6,9,15] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(4,6),(16,1),(18,1),(20,1),(22,1),(24,1),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(6,4),(16,1),(17,1),(18,1),(19,1),(20,1),(21,1)] (by decide)

private theorem case16node1 : ¬Holds A [0,1,4,6,15] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case16node0 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case16node2 : ¬Holds A [0,1,6,15] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case16node1 hf hb hp avoid) (no_children A))
    [(0,2),(0,4),(0,0),(0,4)] (by decide)

private theorem case16node3 : ¬Holds A [0,1,15] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case16node2 hf hb hp avoid) (no_children A))
    [(0,0),(1,8),(0,5),(9,4),(0,2),(16,1),(18,1),(1,4),(0,2),(3,7)] (by decide)

private theorem case16node4 : ¬Holds A [0,2,3,10,14,15] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (no_children A)
    [(2,2),(0,4),(6,3),(0,2),(8,3),(0,6),(0,4)] (by decide)

private theorem case16node5 : ¬Holds A [0,2,3,15] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case16node4 hf hb hp avoid) (no_children A))
    [(0,4),(3,3),(2,2),(9,4),(0,0),(16,1),(18,1),(2,2),(2,2),(3,7)] (by decide)

private theorem case16node6 : ¬Holds A [0,15] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case16node3 hf hb hp avoid) (add_child (case16node5 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case16node7 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case16node6 hf hb hp avoid) (no_children A))
    [(0,0),(17,1),(19,1),(21,1),(23,1),(25,1),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(16,1),(17,1),(18,1),(19,1),(20,1),(21,1),(22,1)] (by decide)

private theorem case16node8 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case16node7 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified16 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 16))
    (hp : ∀ x<16, Protected A x) : ∃ s∈boundaryCatalog 16, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case16node8 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 17)) (hp : ∀ x<17, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 17, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case17node0 : ¬Holds A [0,1,3,4,11,15,16] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (no_children A)
    [(3,2),(0,4),(7,3),(0,2),(9,3),(4,7),(0,4),(1,4)] (by decide)

private theorem case17node1 : ¬Holds A [0,1,4,16] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case17node0 hf hb hp avoid) (no_children A))
    [(1,4),(4,3),(1,5),(10,4),(0,0),(17,1),(19,1),(21,1),(4,2),(3,2),(4,7)] (by decide)

private theorem case17node2 : ¬Holds A [0,1,3,7,9,10,16] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(3,7),(17,1),(19,1),(21,1),(23,1),(25,1),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(7,4),(17,1),(18,1),(19,1),(20,1),(21,1),(22,1)] (by decide)

private theorem case17node3 : ¬Holds A [0,1,3,7,10,16] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case17node2 hf hb hp avoid) (no_children A))
    [(0,9),(0,0),(0,4),(1,3),(1,4),(18,1),(20,1),(22,1),(24,1),(0,4),(0,4),(0,2),(1,4)] (by decide)

private theorem case17node4 : ¬Holds A [0,1,7,10,16] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case17node3 hf hb hp avoid) (no_children A))
    [(0,2),(1,4),(1,4),(0,0)] (by decide)

private theorem case17node5 : ¬Holds A [0,1,16] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case17node1 hf hb hp avoid) (add_child (case17node4 hf hb hp avoid) (no_children A)))
    [(0,0),(1,3),(0,2),(1,0),(8,5),(0,2),(0,2)] (by decide)

private theorem case17node6 : ¬Holds A [0,2,3,16] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (no_children A)
    [(2,8),(0,9),(3,5),(0,4),(17,1),(19,1),(21,1),(23,1),(25,1),(27,1),(0,9),(3,3),(0,4),(0,2)] (by decide)

private theorem case17node7 : ¬Holds A [0,16] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case17node5 hf hb hp avoid) (add_child (case17node6 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case17node8 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (add_child (case17node7 hf hb hp avoid) (no_children A))
    [(0,0),(18,1),(20,1),(22,1),(24,1),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(17,1),(18,1),(19,1),(20,1),(21,1),(22,1),(23,1),(24,1)] (by decide)

private theorem case17node9 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case17node8 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified17 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 17))
    (hp : ∀ x<17, Protected A x) : ∃ s∈boundaryCatalog 17, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case17node9 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 18)) (hp : ∀ x<18, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 18, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case18node0 : ¬Holds A [0,1,3,17] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (no_children A)
    [(1,9),(3,8),(3,5),(0,4),(1,3),(19,1),(21,1),(23,1),(25,1),(27,1),(3,8),(1,3),(0,4),(1,3)] (by decide)

private theorem case18node1 : ¬Holds A [0,1,5,7,17] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (no_children A)
    [(0,2),(3,2),(4,2),(1,3)] (by decide)

private theorem case18node2 : ¬Holds A [0,1,17] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case18node0 hf hb hp avoid) (add_child (case18node1 hf hb hp avoid) (no_children A)))
    [(0,0),(0,2),(1,0),(1,9),(0,2)] (by decide)

private theorem case18node3 : ¬Holds A [0,2,3,8,17] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(0,9),(18,1),(20,1),(22,1),(24,1),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(2,7),(18,1),(19,1),(20,1),(21,1),(22,1),(23,1),(24,1)] (by decide)

private theorem case18node4 : ¬Holds A [0,2,3,17] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case18node3 hf hb hp avoid) (no_children A))
    [(0,0),(3,8),(0,4),(11,4),(2,2),(18,1),(20,1),(22,1),(24,1),(0,4),(2,2),(5,7),(2,2)] (by decide)

private theorem case18node5 : ¬Holds A [0,17] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case18node2 hf hb hp avoid) (add_child (case18node4 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case18node6 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 17 (by decide)) (add_child (case18node5 hf hb hp avoid) (no_children A))
    [(0,0),(19,1),(21,1),(23,1),(25,1),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(18,1),(19,1),(20,1),(21,1),(22,1),(23,1),(24,1),(25,1)] (by decide)

private theorem case18node7 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case18node6 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified18 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 18))
    (hp : ∀ x<18, Protected A x) : ∃ s∈boundaryCatalog 18, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case18node7 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 19)) (hp : ∀ x<19, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 19, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case19node0 : ¬Holds A [0,1,3,7,12,18] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (no_children A)
    [(0,10),(10,2),(11,2),(0,4),(1,3),(19,1),(21,1),(23,1),(25,1),(27,1),(8,3),(1,3),(0,4),(1,3)] (by decide)

private theorem case19node1 : ¬Holds A [0,1,3,7,18] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case19node0 hf hb hp avoid) (no_children A))
    [(0,4),(1,3),(1,4),(0,10),(0,2),(3,5),(0,0),(3,2),(0,2),(0,10)] (by decide)

private theorem case19node2 : ¬Holds A [0,1,3,10,15,18] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (no_children A)
    [(3,7),(1,8),(11,3),(0,4),(1,3),(19,1),(21,1),(23,1),(25,1),(27,1),(1,8),(1,3),(0,4),(1,3)] (by decide)

private theorem case19node3 : ¬Holds A [0,1,3,18] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case19node1 hf hb hp avoid) (add_child (case19node2 hf hb hp avoid) (no_children A)))
    [(1,3),(0,4),(0,10),(0,2),(0,10),(1,0),(0,4),(0,0)] (by decide)

private theorem case19node4 : ¬Holds A [0,1,5,7,18] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (no_children A)
    [(0,2),(3,2),(4,2),(1,3)] (by decide)

private theorem case19node5 : ¬Holds A [0,1,18] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case19node3 hf hb hp avoid) (add_child (case19node4 hf hb hp avoid) (no_children A)))
    [(0,0),(0,2),(1,0),(0,10),(0,2)] (by decide)

private theorem case19node6 : ¬Holds A [0,2,3,12,18] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (no_children A)
    [(2,9),(0,10),(2,7),(2,6),(0,4),(20,1),(22,1),(24,1),(26,1),(28,1),(30,1),(0,10),(0,4),(2,2),(0,4),(12,4)] (by decide)

private theorem case19node7 : ¬Holds A [0,2,3,18] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case19node6 hf hb hp avoid) (no_children A))
    [(0,4),(3,3),(2,2),(0,10),(10,5),(0,2),(0,0),(2,2),(2,2),(0,10)] (by decide)

private theorem case19node8 : ¬Holds A [0,18] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case19node5 hf hb hp avoid) (add_child (case19node7 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case19node9 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (add_child (case19node8 hf hb hp avoid) (no_children A))
    [(0,0),(20,1),(22,1),(24,1),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(19,1),(20,1),(21,1),(22,1),(23,1),(24,1),(25,1),(26,1),(27,1)] (by decide)

private theorem case19node10 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case19node9 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified19 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 19))
    (hp : ∀ x<19, Protected A x) : ∃ s∈boundaryCatalog 19, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case19node10 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 20)) (hp : ∀ x<20, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 20, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case20node0 : ¬Holds A [0,1,4,13,19] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(13,4),(17,2),(20,1),(22,1),(24,1),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(13,2),(12,2),(1,10),(20,1),(21,1),(22,1),(23,1),(24,1)] (by decide)

private theorem case20node1 : ¬Holds A [0,1,4,19] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case20node0 hf hb hp avoid) (no_children A))
    [(1,4),(4,3),(1,5),(1,10),(11,5),(0,2),(0,0),(21,1),(4,2),(3,2),(1,10)] (by decide)

private theorem case20node2 : ¬Holds A [0,1,3,8,12,19] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(1,8),(12,3),(3,6),(21,1),(23,1),(25,1),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(12,2),(11,2),(0,10),(3,5),(20,1),(21,1),(22,1)] (by decide)

private theorem case20node3 : ¬Holds A [0,1,8,12,19] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case20node2 hf hb hp avoid) (no_children A))
    [(0,2),(0,5),(4,3),(0,0)] (by decide)

private theorem case20node4 : ¬Holds A [0,1,19] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case20node1 hf hb hp avoid) (add_child (case20node3 hf hb hp avoid) (no_children A)))
    [(0,0),(1,3),(0,2),(1,10),(1,0),(0,2),(0,2)] (by decide)

private theorem case20node5 : ¬Holds A [0,2,3,5,19] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (no_children A)
    [(3,9),(0,6),(5,5),(2,4),(3,3),(21,1),(23,1),(25,1),(27,1),(29,1),(31,1),(33,1),(0,6),(3,3),(2,4),(3,3),(0,2)] (by decide)

private theorem case20node6 : ¬Holds A [0,2,3,8,12,19] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (no_children A)
    [(2,4),(2,2),(7,2),(3,9),(0,2),(8,3),(2,2),(0,2)] (by decide)

private theorem case20node7 : ¬Holds A [0,2,3,19] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case20node5 hf hb hp avoid) (add_child (case20node6 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case20node8 : ¬Holds A [0,19] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case20node4 hf hb hp avoid) (add_child (case20node7 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case20node9 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 19 (by decide)) (add_child (case20node8 hf hb hp avoid) (no_children A))
    [(0,0),(21,1),(23,1),(25,1),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(20,1),(21,1),(22,1),(23,1),(24,1),(25,1),(26,1),(27,1),(28,1)] (by decide)

private theorem case20node10 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case20node9 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified20 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 20))
    (hp : ∀ x<20, Protected A x) : ∃ s∈boundaryCatalog 20, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case20node10 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 21)) (hp : ∀ x<21, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 21, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case21node0 : ¬Holds A [0,1,3,4,20] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (no_children A)
    [(0,11),(4,9),(0,5),(1,4),(0,4),(3,2),(22,1),(24,1),(26,1),(28,1),(30,1),(0,5),(4,3),(1,4),(0,2),(3,2)] (by decide)

private theorem case21node1 : ¬Holds A [0,1,4,6,20] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (no_children A)
    [(4,2),(1,4),(0,4),(0,2),(6,8),(10,6),(0,4),(0,4)] (by decide)

private theorem case21node2 : ¬Holds A [0,1,4,20] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case21node0 hf hb hp avoid) (add_child (case21node1 hf hb hp avoid) (no_children A)))
    [(0,2),(0,0),(1,0),(0,0)] (by decide)

private theorem case21node3 : ¬Holds A [0,1,3,8,12,20] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(1,8),(12,3),(3,6),(21,1),(23,1),(25,1),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(12,2),(11,2),(0,10),(3,5),(1,3),(21,1),(22,1)] (by decide)

private theorem case21node4 : ¬Holds A [0,1,8,12,20] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case21node3 hf hb hp avoid) (no_children A))
    [(0,2),(0,5),(4,3),(0,0)] (by decide)

private theorem case21node5 : ¬Holds A [0,1,20] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case21node2 hf hb hp avoid) (add_child (case21node4 hf hb hp avoid) (no_children A)))
    [(0,0),(1,3),(0,2),(0,11),(1,0),(0,2),(0,2)] (by decide)

private theorem case21node6 : ¬Holds A [0,2,3,5,20] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (no_children A)
    [(2,10),(0,6),(5,5),(2,4),(3,3),(21,1),(23,1),(25,1),(27,1),(29,1),(31,1),(33,1),(0,6),(3,3),(2,4),(3,3),(0,2)] (by decide)

private theorem case21node7 : ¬Holds A [0,2,3,8,12,20] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (no_children A)
    [(2,4),(2,2),(7,2),(2,10),(0,2),(8,3),(2,2),(0,2)] (by decide)

private theorem case21node8 : ¬Holds A [0,2,3,20] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case21node6 hf hb hp avoid) (add_child (case21node7 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case21node9 : ¬Holds A [0,20] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case21node5 hf hb hp avoid) (add_child (case21node8 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case21node10 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 20 (by decide)) (add_child (case21node9 hf hb hp avoid) (no_children A))
    [(0,0),(22,1),(24,1),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(21,1),(22,1),(23,1),(24,1),(25,1),(26,1),(27,1),(28,1),(29,1),(30,1)] (by decide)

private theorem case21node11 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case21node10 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified21 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 21))
    (hp : ∀ x<21, Protected A x) : ∃ s∈boundaryCatalog 21, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case21node11 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 22)) (hp : ∀ x<22, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 22, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case22node0 : ¬Holds A [0,1,4,14,18,19,21] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (no_children A)
    [(4,8),(12,2),(13,2),(17,2),(1,4),(14,3),(23,1),(25,1),(27,1),(29,1),(31,1),(33,1),(10,3),(1,4),(0,5),(1,4),(14,3)] (by decide)

private theorem case22node1 : ¬Holds A [0,1,18,19,21] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (add_child (case22node0 hf hb hp avoid) (no_children A))
    [(0,10),(1,10),(1,7),(12,4),(17,2),(0,0),(15,4),(23,1),(25,1),(27,1),(1,10),(1,11),(0,4),(5,9)] (by decide)

private theorem case22node2 : ¬Holds A [0,1,4,14,20,21] := by
  exact hinted_branch hf hb (hp 17 (by decide)) (no_children A)
    [(14,4),(18,2),(19,2),(23,1),(25,1),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(14,2),(13,2),(1,11),(4,6),(22,1),(23,1),(24,1),(25,1)] (by decide)

private theorem case22node3 : ¬Holds A [0,1,4,20,21] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case22node2 hf hb hp avoid) (no_children A))
    [(1,4),(4,3),(1,5),(0,11),(1,11),(0,2),(19,2),(0,0),(4,2),(3,2),(0,11)] (by decide)

private theorem case22node4 : ¬Holds A [0,1,8,12,20,21] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (no_children A)
    [(0,2),(0,5),(4,3),(3,10)] (by decide)

private theorem case22node5 : ¬Holds A [0,1,20,21] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case22node3 hf hb hp avoid) (add_child (case22node4 hf hb hp avoid) (no_children A)))
    [(0,0),(1,3),(0,2),(0,11),(1,0),(0,2),(0,2)] (by decide)

private theorem case22node6 : ¬Holds A [0,1,21] := by
  exact hinted_branch hf hb (hp 20 (by decide)) (add_child (case22node1 hf hb hp avoid) (add_child (case22node5 hf hb hp avoid) (no_children A)))
    [(1,0),(22,1),(24,1),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(0,0),(22,1),(23,1),(24,1),(25,1),(26,1),(27,1),(28,1),(29,1),(30,1)] (by decide)

private theorem case22node7 : ¬Holds A [0,2,3,5,21] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (no_children A)
    [(3,10),(5,9),(0,6),(15,4),(2,4),(22,1),(24,1),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(0,6),(2,4),(0,4),(2,2),(3,3),(0,4)] (by decide)

private theorem case22node8 : ¬Holds A [0,2,3,21] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case22node7 hf hb hp avoid) (no_children A))
    [(2,2),(0,4),(0,4),(0,2),(3,10),(0,0),(0,4)] (by decide)

private theorem case22node9 : ¬Holds A [0,21] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case22node6 hf hb hp avoid) (add_child (case22node8 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case22node10 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (add_child (case22node9 hf hb hp avoid) (no_children A))
    [(0,0),(23,1),(25,1),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(22,1),(23,1),(24,1),(25,1),(26,1),(27,1),(28,1),(29,1),(30,1),(31,1)] (by decide)

private theorem case22node11 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case22node10 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified22 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 22))
    (hp : ∀ x<22, Protected A x) : ∃ s∈boundaryCatalog 22, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case22node11 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 23)) (hp : ∀ x<23, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 23, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case23node0 : ¬Holds A [0,1,5,15,19,20,22] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (no_children A)
    [(0,2),(3,2),(4,2),(1,3)] (by decide)

private theorem case23node1 : ¬Holds A [0,1,19,20,22] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case23node0 hf hb hp avoid) (no_children A))
    [(1,10),(0,12),(8,7),(13,4),(18,2),(0,0),(16,4),(24,1),(26,1),(28,1),(30,1),(0,12),(0,7),(1,4),(0,2),(0,0)] (by decide)

private theorem case23node2 : ¬Holds A [0,1,3,9,21,22] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (no_children A)
    [(1,11),(3,10),(3,7),(1,9),(3,7),(0,4),(23,1),(25,1),(27,1),(29,1),(31,1),(33,1),(3,10),(1,7),(1,3),(3,7),(0,4)] (by decide)

private theorem case23node3 : ¬Holds A [0,1,3,21,22] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case23node2 hf hb hp avoid) (no_children A))
    [(0,4),(1,3),(0,5),(3,10),(0,2),(11,6),(3,10),(3,2),(0,2),(0,0)] (by decide)

private theorem case23node4 : ¬Holds A [0,1,3,4,21,22] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (no_children A)
    [(1,11),(3,10),(3,7),(0,5),(1,4),(0,4),(23,1),(25,1),(27,1),(29,1),(31,1),(33,1),(3,10),(1,4),(3,2),(1,4),(0,4)] (by decide)

private theorem case23node5 : ¬Holds A [0,1,4,6,21,22] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(4,10),(0,7),(1,6),(16,4),(1,9),(23,1),(25,1),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(1,6),(1,6),(1,4),(4,2),(4,3),(1,4)] (by decide)

private theorem case23node6 : ¬Holds A [0,1,21,22] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case23node3 hf hb hp avoid) (add_child (case23node4 hf hb hp avoid) (add_child (case23node5 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case23node7 : ¬Holds A [0,1,22] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (add_child (case23node1 hf hb hp avoid) (add_child (case23node6 hf hb hp avoid) (no_children A)))
    [(1,0),(23,1),(25,1),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(0,0),(23,1),(24,1),(25,1),(26,1),(27,1),(28,1),(29,1),(30,1),(31,1)] (by decide)

private theorem case23node8 : ¬Holds A [0,2,3,5,22] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (no_children A)
    [(0,12),(0,6),(5,5),(2,4),(3,3),(0,4),(23,1),(25,1),(27,1),(29,1),(31,1),(33,1),(0,6),(3,3),(2,4),(3,3),(0,2)] (by decide)

private theorem case23node9 : ¬Holds A [0,2,3,22] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case23node8 hf hb hp avoid) (no_children A))
    [(2,2),(0,4),(0,4),(0,2),(2,11),(0,0),(0,4)] (by decide)

private theorem case23node10 : ¬Holds A [0,22] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case23node7 hf hb hp avoid) (add_child (case23node9 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case23node11 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 22 (by decide)) (add_child (case23node10 hf hb hp avoid) (no_children A))
    [(0,0),(24,1),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(23,1),(24,1),(25,1),(26,1),(27,1),(28,1),(29,1),(30,1),(31,1),(32,1),(33,1)] (by decide)

private theorem case23node12 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case23node11 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified23 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 23))
    (hp : ∀ x<23, Protected A x) : ∃ s∈boundaryCatalog 23, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case23node12 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 24)) (hp : ∀ x<24, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 24, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case24node0 : ¬Holds A [0,1,3,4,23] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (no_children A)
    [(1,12),(3,11),(4,7),(3,7),(0,5),(1,4),(24,1),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(3,11),(0,5),(0,4),(0,5),(0,2),(0,4)] (by decide)

private theorem case24node1 : ¬Holds A [0,1,4,6,9,23] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (no_children A)
    [(0,10),(17,4),(9,8),(24,1),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(9,8),(4,6),(6,4),(6,5),(4,3),(24,1),(25,1),(26,1),(27,1)] (by decide)

private theorem case24node2 : ¬Holds A [0,1,4,6,23] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case24node1 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case24node3 : ¬Holds A [0,1,4,23] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case24node0 hf hb hp avoid) (add_child (case24node2 hf hb hp avoid) (no_children A)))
    [(0,2),(0,0),(1,0),(0,0)] (by decide)

private theorem case24node4 : ¬Holds A [0,1,7,10,23] := by
  exact hinted_branch hf hb (hp 20 (by decide)) (no_children A)
    [(0,11),(21,2),(24,1),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(19,3),(10,7),(0,8),(24,1),(25,1),(26,1),(27,1),(28,1),(29,1),(30,1)] (by decide)

private theorem case24node5 : ¬Holds A [0,1,23] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case24node3 hf hb hp avoid) (add_child (case24node4 hf hb hp avoid) (no_children A)))
    [(0,0),(1,3),(0,2),(1,0),(1,12),(0,2),(0,2)] (by decide)

private theorem case24node6 : ¬Holds A [0,2,3,5,11,23] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(3,11),(5,10),(5,7),(0,6),(5,7),(2,4),(25,1),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(5,10),(3,7),(3,3),(5,7),(2,4),(0,2)] (by decide)

private theorem case24node7 : ¬Holds A [0,2,3,5,23] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case24node6 hf hb hp avoid) (no_children A))
    [(2,4),(3,3),(0,4),(5,10),(2,2),(13,6),(5,10),(0,2),(24,1),(5,2),(2,2),(0,0),(2,2)] (by decide)

private theorem case24node8 : ¬Holds A [0,2,3,8,12,23] := by
  exact hinted_branch hf hb (hp 22 (by decide)) (no_children A)
    [(2,11),(24,1),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(3,10),(24,1),(25,1),(26,1),(27,1),(28,1),(29,1),(30,1),(31,1),(32,1),(33,1)] (by decide)

private theorem case24node9 : ¬Holds A [0,2,3,23] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case24node7 hf hb hp avoid) (add_child (case24node8 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case24node10 : ¬Holds A [0,23] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case24node5 hf hb hp avoid) (add_child (case24node9 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case24node11 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 23 (by decide)) (add_child (case24node10 hf hb hp avoid) (no_children A))
    [(0,0),(25,1),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(24,1),(25,1),(26,1),(27,1),(28,1),(29,1),(30,1),(31,1),(32,1),(33,1),(34,1)] (by decide)

private theorem case24node12 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case24node11 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified24 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 24))
    (hp : ∀ x<24, Protected A x) : ∃ s∈boundaryCatalog 24, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case24node12 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

theorem lengths_13_24 {A : ℕ → Prop} {n : ℕ} (hl : 13≤n) (hu : n≤24)
    (hf : NoThree A) (hb : Between A (some n)) (hp : ∀ x<n, Protected A x) :
    ∃ s∈boundaryCatalog n, ∀ x, A x ↔ x∈s := by
  interval_cases n
  · exact certified13 hf hb hp
  · exact certified14 hf hb hp
  · exact certified15 hf hb hp
  · exact certified16 hf hb hp
  · exact certified17 hf hb hp
  · exact certified18 hf hb hp
  · exact certified19 hf hb hp
  · exact certified20 hf hb hp
  · exact certified21 hf hb hp
  · exact certified22 hf hb hp
  · exact certified23 hf hb hp
  · exact certified24 hf hb hp
end LTS142.Boundary
