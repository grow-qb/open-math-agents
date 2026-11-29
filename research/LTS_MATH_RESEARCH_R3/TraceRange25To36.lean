import BoundaryList

namespace LTS142.Boundary

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option Elab.async false

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 25)) (hp : ∀ x<25, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 25, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case25node0 : ¬Holds A [0,1,3,4,11,24] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (no_children A)
    [(4,8),(3,9),(20,3),(1,11),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(3,9),(16,5),(3,10),(4,11),(0,5),(0,4),(25,1),(26,1),(27,1)] (by decide)

private theorem case25node1 : ¬Holds A [0,1,3,4,24] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (add_child (case25node0 hf hb hp avoid) (no_children A))
    [(0,0),(0,13),(3,7),(0,5),(1,4),(0,4),(3,2),(25,1),(27,1),(29,1),(31,1),(33,1),(0,13),(1,4),(3,2),(1,4),(0,4)] (by decide)

private theorem case25node2 : ¬Holds A [0,1,4,6,9,24] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (no_children A)
    [(6,4),(9,3),(6,5),(0,10),(4,3),(1,4),(0,10),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(9,2),(8,2),(6,10),(4,3),(0,2),(0,10)] (by decide)

private theorem case25node3 : ¬Holds A [0,1,4,6,24] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case25node2 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case25node4 : ¬Holds A [0,1,4,24] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case25node1 hf hb hp avoid) (add_child (case25node3 hf hb hp avoid) (no_children A)))
    [(0,2),(0,0),(1,0),(0,0)] (by decide)

private theorem case25node5 : ¬Holds A [0,1,7,10,24] := by
  exact hinted_branch hf hb (hp 19 (by decide)) (no_children A)
    [(1,10),(18,4),(10,8),(25,1),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(10,8),(10,8),(7,4),(7,5),(0,8),(25,1),(26,1),(27,1),(28,1)] (by decide)

private theorem case25node6 : ¬Holds A [0,1,24] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case25node4 hf hb hp avoid) (add_child (case25node5 hf hb hp avoid) (no_children A)))
    [(0,0),(1,3),(0,2),(1,0),(0,13),(0,2),(0,2)] (by decide)

private theorem case25node7 : ¬Holds A [0,2,3,5,24] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (no_children A)
    [(0,13),(2,12),(0,6),(3,7),(2,4),(3,3),(0,4),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(0,6),(2,4),(0,4),(2,2),(3,3),(0,4)] (by decide)

private theorem case25node8 : ¬Holds A [0,2,3,24] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case25node7 hf hb hp avoid) (no_children A))
    [(2,2),(0,4),(0,4),(0,2),(0,13),(0,0),(0,4)] (by decide)

private theorem case25node9 : ¬Holds A [0,24] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case25node6 hf hb hp avoid) (add_child (case25node8 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case25node10 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 24 (by decide)) (add_child (case25node9 hf hb hp avoid) (no_children A))
    [(0,0),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(25,1),(26,1),(27,1),(28,1),(29,1),(30,1),(31,1),(32,1),(33,1),(34,1),(35,1),(36,1)] (by decide)

private theorem case25node11 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case25node10 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified25 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 25))
    (hp : ∀ x<25, Protected A x) : ∃ s∈boundaryCatalog 25, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case25node11 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 26)) (hp : ∀ x<26, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 26, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case26node0 : ¬Holds A [0,1,16,22,23,25] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (no_children A)
    [(7,10),(9,8),(1,5),(10,4),(0,12),(0,2),(13,4),(21,2),(0,9),(1,3),(4,7)] (by decide)

private theorem case26node1 : ¬Holds A [0,1,22,23,25] := by
  exact hinted_branch hf hb (hp 19 (by decide)) (add_child (case26node0 hf hb hp avoid) (no_children A))
    [(19,4),(20,2),(21,2),(0,0),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(18,3),(21,2),(1,13),(0,12),(22,2),(1,7),(26,1),(27,1),(28,1)] (by decide)

private theorem case26node2 : ¬Holds A [0,1,4,6,18,24,25] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (no_children A)
    [(0,4),(0,2),(4,2),(0,10),(0,2)] (by decide)

private theorem case26node3 : ¬Holds A [0,1,4,24,25] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (add_child (case26node2 hf hb hp avoid) (no_children A))
    [(0,13),(4,11),(4,7),(0,10),(0,5),(1,4),(0,0),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(1,13),(0,5),(6,10),(0,5),(0,2),(0,0)] (by decide)

private theorem case26node4 : ¬Holds A [0,1,7,10,24,25] := by
  exact hinted_branch hf hb (hp 19 (by decide)) (no_children A)
    [(1,10),(18,4),(23,2),(10,7),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(10,8),(17,5),(7,4),(23,2),(0,8),(7,4),(26,1),(27,1),(28,1)] (by decide)

private theorem case26node5 : ¬Holds A [0,1,24,25] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case26node3 hf hb hp avoid) (add_child (case26node4 hf hb hp avoid) (no_children A)))
    [(0,0),(1,3),(0,2),(1,0),(0,13),(0,2),(0,2)] (by decide)

private theorem case26node6 : ¬Holds A [0,1,25] := by
  exact hinted_branch hf hb (hp 24 (by decide)) (add_child (case26node1 hf hb hp avoid) (add_child (case26node5 hf hb hp avoid) (no_children A)))
    [(1,0),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(0,0),(26,1),(27,1),(28,1),(29,1),(30,1),(31,1),(32,1),(33,1),(34,1),(35,1),(36,1)] (by decide)

private theorem case26node7 : ¬Holds A [0,2,3,5,12,25] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(5,11),(12,3),(13,7),(3,10),(5,8),(0,6),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(12,2),(11,2),(0,10),(3,3),(0,6),(3,10),(0,2)] (by decide)

private theorem case26node8 : ¬Holds A [0,2,3,5,25] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (add_child (case26node7 hf hb hp avoid) (no_children A))
    [(0,0),(3,12),(0,6),(3,7),(2,4),(3,3),(0,4),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(0,6),(2,4),(0,4),(2,2),(3,3),(0,4)] (by decide)

private theorem case26node9 : ¬Holds A [0,2,3,8,12,25] := by
  exact hinted_branch hf hb (hp 22 (by decide)) (no_children A)
    [(2,11),(23,2),(26,1),(28,1),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(21,3),(12,7),(8,5),(26,1),(27,1),(28,1),(29,1),(30,1),(31,1),(32,1),(33,1)] (by decide)

private theorem case26node10 : ¬Holds A [0,2,3,25] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case26node8 hf hb hp avoid) (add_child (case26node9 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case26node11 : ¬Holds A [0,25] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case26node6 hf hb hp avoid) (add_child (case26node10 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case26node12 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 25 (by decide)) (add_child (case26node11 hf hb hp avoid) (no_children A))
    [(0,0),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(26,1),(27,1),(28,1),(29,1),(30,1),(31,1),(32,1),(33,1),(34,1),(35,1),(36,1),(37,1)] (by decide)

private theorem case26node13 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case26node12 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified26 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 26))
    (hp : ∀ x<26, Protected A x) : ∃ s∈boundaryCatalog 26, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case26node13 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 27)) (hp : ∀ x<27, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 27, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case27node0 : ¬Holds A [0,1,4,23,24,26] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(0,14),(4,11),(11,7),(4,7),(1,9),(0,5),(23,2),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(4,11),(4,12),(1,4),(1,5),(0,5),(1,4)] (by decide)

private theorem case27node1 : ¬Holds A [0,1,7,10,23,24,26] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (no_children A)
    [(1,12),(7,4),(0,8),(7,9),(20,4),(22,2),(10,9),(0,6),(28,1),(30,1),(32,1),(34,1),(36,1),(7,4),(0,8),(7,9),(1,4),(0,2),(10,9)] (by decide)

private theorem case27node2 : ¬Holds A [0,1,23,24,26] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case27node0 hf hb hp avoid) (add_child (case27node1 hf hb hp avoid) (no_children A)))
    [(0,0),(1,3),(0,2),(1,0),(1,12),(0,2),(0,2)] (by decide)

private theorem case27node3 : ¬Holds A [0,1,3,11,12,16,25,26] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (no_children A)
    [(1,3),(0,4),(7,3),(0,2),(11,2),(10,2),(0,4),(3,5)] (by decide)

private theorem case27node4 : ¬Holds A [0,1,3,12,25,26] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (add_child (case27node3 hf hb hp avoid) (no_children A))
    [(3,10),(20,4),(12,8),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(19,4),(12,8),(24,2),(1,13),(0,0),(27,1),(28,1),(29,1),(30,1),(31,1)] (by decide)

private theorem case27node5 : ¬Holds A [0,1,3,7,17,22,25,26] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (no_children A)
    [(1,4),(5,2),(0,2),(3,8),(7,6),(0,2),(0,2)] (by decide)

private theorem case27node6 : ¬Holds A [0,1,3,25,26] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (add_child (case27node4 hf hb hp avoid) (add_child (case27node5 hf hb hp avoid) (no_children A)))
    [(0,0),(3,12),(3,12),(3,7),(0,9),(1,0),(24,2),(1,3),(28,1),(30,1),(32,1),(34,1),(36,1),(1,13),(3,12),(0,4),(0,5),(0,2),(0,4)] (by decide)

private theorem case27node7 : ¬Holds A [0,1,3,4,25,26] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (no_children A)
    [(3,2),(0,4),(1,4),(0,2),(1,13),(4,12),(0,4),(1,4)] (by decide)

private theorem case27node8 : ¬Holds A [0,1,4,6,25,26] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (no_children A)
    [(4,2),(1,4),(0,4),(0,2),(1,13),(4,12),(0,4),(0,4)] (by decide)

private theorem case27node9 : ¬Holds A [0,1,25,26] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case27node6 hf hb hp avoid) (add_child (case27node7 hf hb hp avoid) (add_child (case27node8 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case27node10 : ¬Holds A [0,1,26] := by
  exact hinted_branch hf hb (hp 25 (by decide)) (add_child (case27node2 hf hb hp avoid) (add_child (case27node9 hf hb hp avoid) (no_children A)))
    [(1,0),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(0,0),(27,1),(28,1),(29,1),(30,1),(31,1),(32,1),(33,1),(34,1),(35,1),(36,1),(37,1)] (by decide)

private theorem case27node11 : ¬Holds A [0,2,3,5,11,26] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(0,14),(2,13),(5,7),(0,6),(5,7),(2,4),(3,3),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(2,13),(3,7),(3,3),(5,7),(2,4),(0,2)] (by decide)

private theorem case27node12 : ¬Holds A [0,2,3,5,16,24,26] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,3),(2,2),(2,8),(0,6),(0,2),(12,7),(2,2),(2,2),(2,8)] (by decide)

private theorem case27node13 : ¬Holds A [0,2,3,5,26] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case27node11 hf hb hp avoid) (add_child (case27node12 hf hb hp avoid) (no_children A)))
    [(2,4),(3,3),(0,4),(2,13),(2,2),(0,14),(14,7),(0,2),(1,0),(5,2),(2,2),(0,0),(2,2)] (by decide)

private theorem case27node14 : ¬Holds A [0,2,3,8,12,26] := by
  exact hinted_branch hf hb (hp 17 (by decide)) (no_children A)
    [(8,10),(8,5),(12,8),(20,4),(3,6),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(12,4),(3,6),(8,4),(3,6),(2,6),(2,4),(8,3),(0,2)] (by decide)

private theorem case27node15 : ¬Holds A [0,2,3,26] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case27node13 hf hb hp avoid) (add_child (case27node14 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case27node16 : ¬Holds A [0,26] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case27node10 hf hb hp avoid) (add_child (case27node15 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case27node17 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 26 (by decide)) (add_child (case27node16 hf hb hp avoid) (no_children A))
    [(0,0),(28,1),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(27,1),(28,1),(29,1),(30,1),(31,1),(32,1),(33,1),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1)] (by decide)

private theorem case27node18 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case27node17 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified27 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 27))
    (hp : ∀ x<27, Protected A x) : ∃ s∈boundaryCatalog 27, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case27node18 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 28)) (hp : ∀ x<28, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 28, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case28node0 : ¬Holds A [0,1,6,18,24,25,27] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (no_children A)
    [(0,4),(0,2),(5,2),(0,10),(0,2)] (by decide)

private theorem case28node1 : ¬Holds A [0,1,24,25,27] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (add_child (case28node0 hf hb hp avoid) (no_children A))
    [(0,13),(1,13),(1,14),(0,10),(16,5),(17,6),(0,0),(24,2),(28,1),(30,1),(32,1),(34,1),(36,1),(1,13),(1,14),(6,10),(0,5),(0,2),(0,0)] (by decide)

private theorem case28node2 : ¬Holds A [0,1,3,12,26,27] := by
  exact hinted_branch hf hb (hp 25 (by decide)) (no_children A)
    [(25,2),(0,13),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(1,12),(3,10),(28,1),(29,1),(30,1),(31,1),(32,1),(33,1),(34,1),(35,1),(36,1),(37,1)] (by decide)

private theorem case28node3 : ¬Holds A [0,1,3,26,27] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (add_child (case28node2 hf hb hp avoid) (no_children A))
    [(0,0),(0,14),(1,14),(3,7),(0,9),(17,6),(0,4),(1,3),(28,1),(30,1),(32,1),(34,1),(36,1),(0,14),(1,14),(0,4),(0,5),(0,2),(0,4)] (by decide)

private theorem case28node4 : ¬Holds A [0,1,3,4,26,27] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (no_children A)
    [(3,2),(0,4),(1,4),(0,2),(0,14),(4,12),(0,4),(1,4)] (by decide)

private theorem case28node5 : ¬Holds A [0,1,4,6,26,27] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (no_children A)
    [(4,2),(1,4),(0,4),(0,2),(0,14),(4,12),(0,4),(0,4)] (by decide)

private theorem case28node6 : ¬Holds A [0,1,26,27] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case28node3 hf hb hp avoid) (add_child (case28node4 hf hb hp avoid) (add_child (case28node5 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case28node7 : ¬Holds A [0,1,27] := by
  exact hinted_branch hf hb (hp 26 (by decide)) (add_child (case28node1 hf hb hp avoid) (add_child (case28node6 hf hb hp avoid) (no_children A)))
    [(1,0),(28,1),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(0,0),(28,1),(29,1),(30,1),(31,1),(32,1),(33,1),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1)] (by decide)

private theorem case28node8 : ¬Holds A [0,2,3,5,14,27] := by
  exact hinted_branch hf hb (hp 23 (by decide)) (no_children A)
    [(5,10),(3,12),(3,12),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(21,4),(3,12),(14,4),(3,13),(28,1),(29,1),(30,1),(31,1),(32,1),(33,1),(34,1)] (by decide)

private theorem case28node9 : ¬Holds A [0,2,3,5,9,19,24,27] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (no_children A)
    [(2,4),(3,3),(0,4),(9,6),(2,2),(5,5),(9,6),(0,2),(2,8),(5,2),(2,2),(3,9),(2,2)] (by decide)

private theorem case28node10 : ¬Holds A [0,2,3,5,27] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (add_child (case28node8 hf hb hp avoid) (add_child (case28node9 hf hb hp avoid) (no_children A)))
    [(0,0),(5,12),(5,12),(5,7),(0,6),(1,0),(2,4),(28,1),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(3,13),(0,6),(2,4),(0,4),(2,2),(2,4),(3,3)] (by decide)

private theorem case28node11 : ¬Holds A [0,2,3,8,12,27] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(3,13),(12,3),(3,6),(3,10),(19,5),(8,3),(3,10),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(12,2),(11,2),(0,10),(3,5),(8,3),(3,10),(0,2)] (by decide)

private theorem case28node12 : ¬Holds A [0,2,3,27] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case28node10 hf hb hp avoid) (add_child (case28node11 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case28node13 : ¬Holds A [0,27] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case28node7 hf hb hp avoid) (add_child (case28node12 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case28node14 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (add_child (case28node13 hf hb hp avoid) (no_children A))
    [(0,0),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(28,1),(29,1),(30,1),(31,1),(32,1),(33,1),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1)] (by decide)

private theorem case28node15 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case28node14 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified28 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 28))
    (hp : ∀ x<28, Protected A x) : ∃ s∈boundaryCatalog 28, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case28node15 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 29)) (hp : ∀ x<29, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 29, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case29node0 : ¬Holds A [0,1,16,25,26,28] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (no_children A)
    [(4,13),(1,3),(0,2),(7,10),(8,5),(0,2),(0,2)] (by decide)

private theorem case29node1 : ¬Holds A [0,1,15,17,18,25,26,28] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (no_children A)
    [(4,12),(1,3),(0,2),(10,9),(12,4),(0,2),(0,2)] (by decide)

private theorem case29node2 : ¬Holds A [0,1,25,26,28] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (add_child (case29node0 hf hb hp avoid) (add_child (case29node1 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0),(14,7),(19,4),(24,2),(1,11),(22,4),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(0,15),(0,15),(13,7),(12,9),(1,6),(22,4),(0,2),(24,2)] (by decide)

private theorem case29node3 : ¬Holds A [0,1,3,4,9,13,27,28] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(4,13),(13,3),(4,6),(4,10),(20,5),(26,2),(4,10),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(13,2),(12,2),(1,10),(0,5),(9,3),(4,10),(0,2),(0,5)] (by decide)

private theorem case29node4 : ¬Holds A [0,1,3,4,27,28] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case29node3 hf hb hp avoid) (no_children A))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(3,13),(0,4),(1,4)] (by decide)

private theorem case29node5 : ¬Holds A [0,1,3,7,9,10,12,27,28] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(10,3),(7,4),(0,10),(9,2),(12,9),(3,10),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(12,2),(9,2),(0,10),(9,2),(1,3),(3,10),(7,2)] (by decide)

private theorem case29node6 : ¬Holds A [0,1,3,7,10,27,28] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (add_child (case29node5 hf hb hp avoid) (no_children A))
    [(3,5),(7,4),(7,4),(0,8),(1,10),(0,4),(1,3),(1,4),(1,10),(29,1),(31,1),(33,1),(0,0),(7,4),(1,3),(3,13),(0,4)] (by decide)

private theorem case29node7 : ¬Holds A [0,1,3,8,12,27,28] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(8,5),(12,4),(8,7),(3,6),(20,5),(26,2),(8,3),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(1,8),(8,11),(8,3),(12,9),(0,4),(8,3),(0,2),(0,13)] (by decide)

private theorem case29node8 : ¬Holds A [0,1,3,27,28] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case29node4 hf hb hp avoid) (add_child (case29node6 hf hb hp avoid) (add_child (case29node7 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case29node9 : ¬Holds A [0,1,4,6,9,13,15,27,28] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(4,13),(13,3),(13,2),(4,10),(6,4),(26,2),(4,10),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(13,2),(12,2),(1,10),(4,3),(9,3),(4,10),(0,2),(4,3)] (by decide)

private theorem case29node10 : ¬Holds A [0,1,4,6,9,27,28] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (add_child (case29node9 hf hb hp avoid) (no_children A))
    [(1,6),(6,4),(0,0),(4,3),(1,4),(4,13),(4,2),(0,10),(0,4),(29,1),(31,1),(33,1),(6,4),(1,4),(4,2),(0,4),(4,13)] (by decide)

private theorem case29node11 : ¬Holds A [0,1,4,6,27,28] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case29node10 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case29node12 : ¬Holds A [0,1,27,28] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case29node8 hf hb hp avoid) (add_child (case29node4 hf hb hp avoid) (add_child (case29node11 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case29node13 : ¬Holds A [0,1,28] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (add_child (case29node2 hf hb hp avoid) (add_child (case29node12 hf hb hp avoid) (no_children A)))
    [(1,0),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(0,0),(29,1),(30,1),(31,1),(32,1),(33,1),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1)] (by decide)

private theorem case29node14 : ¬Holds A [0,2,3,5,12,28] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(2,14),(12,3),(5,8),(3,10),(5,8),(0,6),(3,10),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(12,2),(11,2),(0,10),(3,3),(0,6),(3,10),(0,2)] (by decide)

private theorem case29node15 : ¬Holds A [0,2,3,5,19,26,28] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (no_children A)
    [(2,4),(3,3),(0,4),(3,9),(2,2),(0,14),(14,7),(0,2),(24,3),(5,2),(2,2),(3,9),(2,2)] (by decide)

private theorem case29node16 : ¬Holds A [0,2,3,5,28] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (add_child (case29node14 hf hb hp avoid) (add_child (case29node15 hf hb hp avoid) (no_children A)))
    [(0,0),(0,15),(0,6),(3,7),(2,4),(3,3),(0,4),(1,0),(2,2),(30,1),(32,1),(34,1),(36,1),(0,6),(2,4),(0,4),(2,2),(3,3),(0,4)] (by decide)

private theorem case29node17 : ¬Holds A [0,2,3,8,12,28] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(3,6),(2,7),(2,14),(8,3),(3,10),(18,6),(2,6),(0,4),(29,1),(31,1),(33,1),(35,1),(37,1),(39,1),(8,4),(9,4),(8,3),(2,4),(8,11),(0,2)] (by decide)

private theorem case29node18 : ¬Holds A [0,2,3,28] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case29node16 hf hb hp avoid) (add_child (case29node17 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case29node19 : ¬Holds A [0,28] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case29node13 hf hb hp avoid) (add_child (case29node18 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case29node20 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 28 (by decide)) (add_child (case29node19 hf hb hp avoid) (no_children A))
    [(0,0),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(29,1),(30,1),(31,1),(32,1),(33,1),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1)] (by decide)

private theorem case29node21 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case29node20 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified29 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 29))
    (hp : ∀ x<29, Protected A x) : ∃ s∈boundaryCatalog 29, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case29node21 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 30)) (hp : ∀ x<30, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 30, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case30node0 : ¬Holds A [0,1,17,21,26,27,29] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (no_children A)
    [(5,13),(1,4),(1,9),(0,2),(9,5),(15,7),(0,4),(7,11)] (by decide)

private theorem case30node1 : ¬Holds A [0,1,24,26,27,29] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(1,15),(1,14),(19,6),(18,4),(23,4),(24,2),(21,4),(22,3),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(0,14),(0,14),(12,7),(19,6),(0,6),(21,4),(22,3)] (by decide)

private theorem case30node2 : ¬Holds A [0,1,26,27,29] := by
  exact hinted_branch hf hb (hp 25 (by decide)) (add_child (case30node0 hf hb hp avoid) (add_child (case30node1 hf hb hp avoid) (no_children A)))
    [(25,2),(1,0),(23,4),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(23,4),(23,4),(26,2),(0,0),(30,1),(31,1),(32,1),(33,1),(34,1),(35,1),(36,1),(37,1)] (by decide)

private theorem case30node3 : ¬Holds A [0,1,3,4,9,13,28,29] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(4,6),(3,7),(0,10),(9,3),(0,10),(19,6),(0,5),(1,4),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(9,4),(10,4),(9,3),(0,4),(9,11),(0,2),(1,4)] (by decide)

private theorem case30node4 : ¬Holds A [0,1,3,4,28,29] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case30node3 hf hb hp avoid) (no_children A))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,15),(0,4),(1,4)] (by decide)

private theorem case30node5 : ¬Holds A [0,1,3,7,10,28,29] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(7,4),(10,3),(3,5),(1,10),(3,8),(18,6),(1,10),(27,2),(1,3),(31,1),(33,1),(35,1),(37,1),(39,1),(10,2),(9,2),(3,14),(1,3),(8,11),(1,10)] (by decide)

private theorem case30node6 : ¬Holds A [0,1,3,8,12,28,29] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(8,5),(12,4),(8,7),(3,6),(20,5),(3,10),(8,3),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(1,8),(8,11),(8,3),(12,9),(0,4),(8,3),(0,2),(0,13)] (by decide)

private theorem case30node7 : ¬Holds A [0,1,3,28,29] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case30node4 hf hb hp avoid) (add_child (case30node5 hf hb hp avoid) (add_child (case30node6 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case30node8 : ¬Holds A [0,1,4,6,28,29] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(1,15),(6,12),(6,12),(0,7),(1,6),(0,11),(27,2),(4,3),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(4,13),(1,6),(6,4),(1,4),(4,2),(0,4),(4,3)] (by decide)

private theorem case30node9 : ¬Holds A [0,1,28,29] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case30node7 hf hb hp avoid) (add_child (case30node4 hf hb hp avoid) (add_child (case30node8 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case30node10 : ¬Holds A [0,1,29] := by
  exact hinted_branch hf hb (hp 28 (by decide)) (add_child (case30node2 hf hb hp avoid) (add_child (case30node9 hf hb hp avoid) (no_children A)))
    [(1,0),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(0,0),(30,1),(31,1),(32,1),(33,1),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1)] (by decide)

private theorem case30node11 : ¬Holds A [0,2,3,5,14,29] := by
  exact hinted_branch hf hb (hp 25 (by decide)) (no_children A)
    [(3,12),(2,13),(5,10),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(23,4),(5,10),(0,15),(5,13),(30,1),(31,1),(32,1),(33,1),(34,1),(35,1),(36,1),(37,1)] (by decide)

private theorem case30node12 : ¬Holds A [0,2,3,5,12,13,15,29] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,3),(2,2),(9,4),(12,2),(0,2),(12,4),(2,2),(2,2),(9,4)] (by decide)

private theorem case30node13 : ¬Holds A [0,2,3,5,29] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (add_child (case30node11 hf hb hp avoid) (add_child (case30node12 hf hb hp avoid) (no_children A)))
    [(0,0),(3,14),(3,14),(5,7),(0,6),(19,6),(2,4),(3,3),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(1,0),(0,6),(2,4),(0,4),(2,2),(2,4),(3,3)] (by decide)

private theorem case30node14 : ¬Holds A [0,2,3,8,12,29] := by
  exact hinted_branch hf hb (hp 24 (by decide)) (no_children A)
    [(0,13),(23,4),(2,11),(30,1),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(2,11),(2,11),(3,10),(8,5),(2,7),(30,1),(31,1),(32,1),(33,1),(34,1),(35,1),(36,1)] (by decide)

private theorem case30node15 : ¬Holds A [0,2,3,29] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case30node13 hf hb hp avoid) (add_child (case30node14 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case30node16 : ¬Holds A [0,29] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case30node10 hf hb hp avoid) (add_child (case30node15 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case30node17 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 29 (by decide)) (add_child (case30node16 hf hb hp avoid) (no_children A))
    [(0,0),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(30,1),(31,1),(32,1),(33,1),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1)] (by decide)

private theorem case30node18 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case30node17 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified30 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 30))
    (hp : ∀ x<30, Protected A x) : ∃ s∈boundaryCatalog 30, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case30node18 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 31)) (hp : ∀ x<31, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 31, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case31node0 : ¬Holds A [0,1,18,22,27,28,30] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(0,16),(16,2),(17,2),(12,10),(19,5),(18,3),(0,10),(27,2),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(14,3),(17,6),(0,10),(11,9),(18,3),(0,10),(8,11)] (by decide)

private theorem case31node1 : ¬Holds A [0,1,7,19,25,27,28,30] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (no_children A)
    [(1,4),(5,2),(0,2),(1,10),(8,12),(0,2),(0,2)] (by decide)

private theorem case31node2 : ¬Holds A [0,1,25,27,28,30] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (add_child (case31node1 hf hb hp avoid) (no_children A))
    [(1,13),(1,14),(0,16),(1,10),(17,5),(23,3),(0,0),(20,6),(27,2),(31,1),(33,1),(35,1),(37,1),(39,1),(1,14),(0,16),(7,10),(1,5),(8,11),(0,0)] (by decide)

private theorem case31node3 : ¬Holds A [0,1,27,28,30] := by
  exact hinted_branch hf hb (hp 26 (by decide)) (add_child (case31node0 hf hb hp avoid) (add_child (case31node2 hf hb hp avoid) (no_children A)))
    [(26,2),(1,0),(24,4),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(24,4),(24,4),(27,2),(0,0),(31,1),(32,1),(33,1),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1)] (by decide)

private theorem case31node4 : ¬Holds A [0,1,3,4,9,13,29,30] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(4,6),(3,7),(0,10),(9,3),(0,10),(19,6),(0,5),(28,2),(0,4),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(9,4),(10,4),(9,3),(0,4),(9,11),(0,2),(1,4)] (by decide)

private theorem case31node5 : ¬Holds A [0,1,3,4,29,30] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case31node4 hf hb hp avoid) (no_children A))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,15),(0,4),(1,4)] (by decide)

private theorem case31node6 : ¬Holds A [0,1,3,7,10,29,30] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(7,4),(10,3),(3,5),(1,10),(3,8),(7,12),(1,10),(0,4),(1,3),(31,1),(33,1),(35,1),(37,1),(39,1),(10,2),(9,2),(3,14),(1,3),(7,12),(1,10)] (by decide)

private theorem case31node7 : ¬Holds A [0,1,3,7,8,12,29,30] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(6,2),(1,3),(8,3),(7,2),(0,2),(3,5),(7,12),(3,2),(0,2),(7,2)] (by decide)

private theorem case31node8 : ¬Holds A [0,1,3,8,12,29,30] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case31node7 hf hb hp avoid) (no_children A))
    [(1,3),(6,2),(7,2),(0,2),(3,6),(8,3),(4,3),(0,0)] (by decide)

private theorem case31node9 : ¬Holds A [0,1,3,29,30] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case31node5 hf hb hp avoid) (add_child (case31node6 hf hb hp avoid) (add_child (case31node8 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case31node10 : ¬Holds A [0,1,4,6,29,30] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (no_children A)
    [(0,7),(1,6),(6,5),(0,10),(4,3),(1,4),(18,7),(4,2),(28,2),(0,4),(32,1),(34,1),(36,1),(1,6),(4,3),(1,15),(4,3),(0,2),(6,13)] (by decide)

private theorem case31node11 : ¬Holds A [0,1,29,30] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case31node9 hf hb hp avoid) (add_child (case31node5 hf hb hp avoid) (add_child (case31node10 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case31node12 : ¬Holds A [0,1,30] := by
  exact hinted_branch hf hb (hp 29 (by decide)) (add_child (case31node3 hf hb hp avoid) (add_child (case31node11 hf hb hp avoid) (no_children A)))
    [(1,0),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(0,0),(31,1),(32,1),(33,1),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1)] (by decide)

private theorem case31node13 : ¬Holds A [0,2,3,5,14,30] := by
  exact hinted_branch hf hb (hp 23 (by decide)) (no_children A)
    [(5,10),(14,9),(3,12),(14,7),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(14,9),(3,12),(14,4),(3,13),(0,15),(11,4),(2,8),(31,1),(32,1),(33,1),(34,1)] (by decide)

private theorem case31node14 : ¬Holds A [0,2,3,5,9,19,24,30] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (no_children A)
    [(2,4),(3,3),(0,4),(9,6),(2,2),(5,5),(9,6),(0,2),(2,8),(5,2),(2,2),(3,9),(2,2)] (by decide)

private theorem case31node15 : ¬Holds A [0,2,3,5,30] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (add_child (case31node13 hf hb hp avoid) (add_child (case31node14 hf hb hp avoid) (no_children A)))
    [(0,0),(2,15),(2,15),(5,7),(0,6),(1,0),(2,4),(3,3),(0,4),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(0,16),(0,6),(2,4),(0,4),(2,2),(2,4),(3,3)] (by decide)

private theorem case31node16 : ¬Holds A [0,2,3,8,12,30] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(0,16),(12,3),(3,6),(3,10),(3,9),(8,3),(3,10),(2,11),(31,1),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(12,2),(11,2),(0,10),(3,5),(8,3),(3,10),(0,2)] (by decide)

private theorem case31node17 : ¬Holds A [0,2,3,30] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case31node15 hf hb hp avoid) (add_child (case31node16 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case31node18 : ¬Holds A [0,30] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case31node12 hf hb hp avoid) (add_child (case31node17 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case31node19 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 30 (by decide)) (add_child (case31node18 hf hb hp avoid) (no_children A))
    [(0,0),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(31,1),(32,1),(33,1),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1)] (by decide)

private theorem case31node20 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case31node19 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified31 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 31))
    (hp : ∀ x<31, Protected A x) : ∃ s∈boundaryCatalog 31, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case31node20 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 32)) (hp : ∀ x<32, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 32, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case32node0 : ¬Holds A [0,1,19,23,28,29,31] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(0,15),(13,4),(18,6),(17,4),(18,6),(19,6),(20,4),(19,3),(28,2),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(15,5),(1,10),(11,7),(18,6),(9,11),(0,2),(19,3)] (by decide)

private theorem case32node1 : ¬Holds A [0,1,4,22,26,28,29,31] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(0,15),(16,7),(18,5),(11,10),(18,5),(22,3),(0,5),(1,4),(28,2),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(15,8),(4,7),(0,5),(18,5),(9,11),(0,2),(1,4)] (by decide)

private theorem case32node2 : ¬Holds A [0,1,26,28,29,31] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (add_child (case32node1 hf hb hp avoid) (no_children A))
    [(0,14),(0,15),(1,15),(1,10),(21,6),(23,4),(25,4),(26,2),(21,6),(0,0),(33,1),(35,1),(37,1),(39,1),(0,15),(1,15),(1,16),(1,5),(8,11),(7,13)] (by decide)

private theorem case32node3 : ¬Holds A [0,1,28,29,31] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (add_child (case32node0 hf hb hp avoid) (add_child (case32node2 hf hb hp avoid) (no_children A)))
    [(27,2),(1,0),(25,4),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(25,4),(25,4),(28,2),(0,0),(32,1),(33,1),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1)] (by decide)

private theorem case32node4 : ¬Holds A [0,1,3,4,9,13,30,31] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(1,16),(13,3),(4,6),(4,10),(4,9),(9,3),(4,10),(3,11),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(13,2),(12,2),(1,10),(0,5),(9,3),(4,10),(0,2),(0,5)] (by decide)

private theorem case32node5 : ¬Holds A [0,1,3,4,30,31] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case32node4 hf hb hp avoid) (no_children A))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(0,16),(0,4),(1,4)] (by decide)

private theorem case32node6 : ¬Holds A [0,1,3,7,10,28,30,31] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(7,4),(10,3),(3,5),(1,10),(3,8),(18,6),(25,4),(0,4),(28,2),(1,4),(33,1),(35,1),(37,1),(39,1),(10,2),(9,2),(1,16),(1,3),(8,11),(1,10)] (by decide)

private theorem case32node7 : ¬Holds A [0,1,3,7,10,30,31] := by
  exact hinted_branch hf hb (hp 19 (by decide)) (add_child (case32node6 hf hb hp avoid) (no_children A))
    [(1,10),(0,11),(3,8),(10,7),(23,5),(29,2),(7,4),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(3,8),(3,8),(7,4),(3,5),(0,8),(7,4),(1,3),(3,5),(0,0)] (by decide)

private theorem case32node8 : ¬Holds A [0,1,3,8,12,30,31] := by
  exact hinted_branch hf hb (hp 23 (by decide)) (no_children A)
    [(1,12),(0,13),(3,10),(29,2),(8,12),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(3,10),(19,7),(8,10),(1,8),(3,6),(29,2),(8,5),(1,8),(32,1),(33,1),(34,1)] (by decide)

private theorem case32node9 : ¬Holds A [0,1,3,30,31] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case32node5 hf hb hp avoid) (add_child (case32node7 hf hb hp avoid) (add_child (case32node8 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case32node10 : ¬Holds A [0,1,4,6,9,30,31] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (no_children A)
    [(6,4),(9,3),(6,5),(0,10),(4,3),(1,4),(18,7),(4,2),(9,12),(0,4),(32,1),(34,1),(36,1),(9,2),(8,2),(0,16),(4,3),(0,2),(0,10)] (by decide)

private theorem case32node11 : ¬Holds A [0,1,4,6,30,31] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case32node10 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case32node12 : ¬Holds A [0,1,30,31] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case32node9 hf hb hp avoid) (add_child (case32node5 hf hb hp avoid) (add_child (case32node11 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case32node13 : ¬Holds A [0,1,31] := by
  exact hinted_branch hf hb (hp 30 (by decide)) (add_child (case32node3 hf hb hp avoid) (add_child (case32node12 hf hb hp avoid) (no_children A)))
    [(1,0),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(0,0),(32,1),(33,1),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1)] (by decide)

private theorem case32node14 : ¬Holds A [0,2,3,5,9,11,12,31] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(11,2),(0,10),(5,8),(9,2),(3,10),(2,4),(3,3),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(11,2),(11,2),(0,10),(3,3),(9,2),(3,10),(0,2)] (by decide)

private theorem case32node15 : ¬Holds A [0,2,3,5,9,31] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case32node14 hf hb hp avoid) (no_children A))
    [(0,6),(0,0),(2,4),(3,3),(0,4),(3,7),(2,2),(17,8),(0,10),(0,2),(9,12),(2,4),(0,4),(2,2),(0,4),(3,7)] (by decide)

private theorem case32node16 : ¬Holds A [0,2,3,5,9,12,31] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(5,5),(0,10),(5,8),(0,6),(3,10),(2,4),(3,3),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(12,2),(11,2),(0,10),(3,3),(0,6),(3,10),(0,2)] (by decide)

private theorem case32node17 : ¬Holds A [0,2,3,5,31] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case32node15 hf hb hp avoid) (add_child (case32node16 hf hb hp avoid) (no_children A)))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(5,14),(2,2),(2,2),(0,0)] (by decide)

private theorem case32node18 : ¬Holds A [0,2,3,8,11,12,31] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(8,4),(11,2),(8,5),(2,10),(10,2),(3,9),(2,10),(3,5),(0,4),(32,1),(34,1),(36,1),(38,1),(40,1),(42,1),(11,2),(10,2),(3,15),(10,2),(2,2),(2,10),(3,5)] (by decide)

private theorem case32node19 : ¬Holds A [0,2,3,8,12,31] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case32node18 hf hb hp avoid) (no_children A))
    [(2,4),(2,2),(7,2),(0,0),(0,2),(8,3),(2,2),(0,2)] (by decide)

private theorem case32node20 : ¬Holds A [0,2,3,31] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case32node17 hf hb hp avoid) (add_child (case32node19 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case32node21 : ¬Holds A [0,31] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case32node13 hf hb hp avoid) (add_child (case32node20 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case32node22 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 31 (by decide)) (add_child (case32node21 hf hb hp avoid) (no_children A))
    [(0,0),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(32,1),(33,1),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1)] (by decide)

private theorem case32node23 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case32node22 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified32 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 32))
    (hp : ∀ x<32, Protected A x) : ∃ s∈boundaryCatalog 32, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case32node23 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 33)) (hp : ∀ x<33, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 33, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case33node0 : ¬Holds A [0,1,20,24,29,30,32] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (no_children A)
    [(11,10),(0,11),(1,15),(14,4),(19,6),(16,5),(17,4),(20,6),(24,4),(0,2),(29,2),(33,1),(0,11),(1,7),(8,7),(1,15),(16,5)] (by decide)

private theorem case33node1 : ¬Holds A [0,1,9,11,23,27,29,30,32] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (no_children A)
    [(1,5),(7,3),(7,3),(0,2),(9,3),(9,2),(0,4),(7,3)] (by decide)

private theorem case33node2 : ¬Holds A [0,1,9,23,27,29,30,32] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (add_child (case33node1 hf hb hp avoid) (no_children A))
    [(0,0),(1,12),(1,15),(17,7),(15,5),(9,8),(1,5),(23,3),(19,5),(0,2),(29,2),(33,1),(1,12),(1,7),(1,5),(3,7),(9,8)] (by decide)

private theorem case33node3 : ¬Holds A [0,1,27,29,30,32] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (add_child (case33node2 hf hb hp avoid) (no_children A))
    [(0,17),(1,15),(1,14),(22,6),(24,4),(26,4),(27,2),(0,0),(24,4),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(1,14),(1,14),(1,10),(8,13),(1,6),(22,6),(0,2),(24,4)] (by decide)

private theorem case33node4 : ¬Holds A [0,1,29,30,32] := by
  exact hinted_branch hf hb (hp 28 (by decide)) (add_child (case33node0 hf hb hp avoid) (add_child (case33node3 hf hb hp avoid) (no_children A)))
    [(28,2),(1,0),(26,4),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(26,4),(26,4),(29,2),(0,0),(33,1),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1)] (by decide)

private theorem case33node5 : ¬Holds A [0,1,3,4,9,13,31,32] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(1,16),(13,3),(4,6),(4,10),(4,9),(9,3),(4,10),(30,2),(0,5),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(13,2),(12,2),(1,10),(0,5),(9,3),(4,10),(0,2),(0,5)] (by decide)

private theorem case33node6 : ¬Holds A [0,1,3,4,10,15,31,32] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case33node7 : ¬Holds A [0,1,3,4,31,32] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case33node5 hf hb hp avoid) (add_child (case33node6 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case33node8 : ¬Holds A [0,1,3,7,10,12,31,32] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(7,4),(10,3),(10,2),(1,10),(7,6),(8,3),(19,7),(0,4),(1,3),(1,4),(33,1),(35,1),(37,1),(39,1),(10,2),(9,2),(1,16),(1,3),(8,3),(1,10)] (by decide)

private theorem case33node9 : ¬Holds A [0,1,3,7,10,31,32] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (add_child (case33node8 hf hb hp avoid) (no_children A))
    [(0,0),(7,4),(0,8),(3,7),(0,9),(3,8),(0,4),(1,3),(1,4),(30,2),(0,2),(34,1),(36,1),(7,4),(0,8),(0,4),(1,4),(0,2),(0,4)] (by decide)

private theorem case33node10 : ¬Holds A [0,1,3,8,12,31,32] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(1,8),(12,3),(3,6),(3,10),(3,9),(8,3),(3,10),(12,11),(1,12),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(12,2),(11,2),(0,10),(3,5),(1,3),(3,10),(12,11)] (by decide)

private theorem case33node11 : ¬Holds A [0,1,3,31,32] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case33node7 hf hb hp avoid) (add_child (case33node9 hf hb hp avoid) (add_child (case33node10 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case33node12 : ¬Holds A [0,1,4,6,9,31,32] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(4,6),(1,16),(6,4),(1,6),(0,10),(6,14),(4,3),(1,4),(30,2),(4,2),(34,1),(36,1),(38,1),(40,1),(42,1),(6,4),(6,4),(4,3),(0,10),(6,14),(0,2),(1,4)] (by decide)

private theorem case33node13 : ¬Holds A [0,1,4,6,31,32] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case33node12 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case33node14 : ¬Holds A [0,1,31,32] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case33node11 hf hb hp avoid) (add_child (case33node7 hf hb hp avoid) (add_child (case33node13 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case33node15 : ¬Holds A [0,1,32] := by
  exact hinted_branch hf hb (hp 31 (by decide)) (add_child (case33node4 hf hb hp avoid) (add_child (case33node14 hf hb hp avoid) (no_children A)))
    [(1,0),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(0,0),(33,1),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1)] (by decide)

private theorem case33node16 : ¬Holds A [0,2,3,5,9,11,12,23,29,30,32] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(11,2),(9,4),(9,4),(9,2),(5,7),(2,4),(3,3),(0,4),(3,10),(2,2),(33,1),(35,1),(37,1),(39,1),(5,10),(9,4),(9,2),(5,7),(2,4),(0,2)] (by decide)

private theorem case33node17 : ¬Holds A [0,2,3,5,9,11,23,29,30,32] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case33node16 hf hb hp avoid) (no_children A))
    [(9,2),(0,0),(2,4),(3,3),(0,4),(3,7),(2,2),(5,7),(23,4),(0,2),(2,10),(2,4),(0,4),(2,2),(0,4),(3,7)] (by decide)

private theorem case33node18 : ¬Holds A [0,2,3,5,11,23,29,30,32] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case33node17 hf hb hp avoid) (no_children A))
    [(3,3),(0,4),(0,0),(2,2),(0,16),(5,7),(0,2),(5,10),(0,4),(0,0),(0,2)] (by decide)

private theorem case33node19 : ¬Holds A [0,2,3,5,29,30,32] := by
  exact hinted_branch hf hb (hp 17 (by decide)) (add_child (case33node18 hf hb hp avoid) (no_children A))
    [(5,13),(3,14),(0,16),(5,10),(21,5),(22,6),(0,0),(29,2),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(3,14),(0,16),(2,10),(5,5),(3,3),(0,0),(0,6),(0,2)] (by decide)

private theorem case33node20 : ¬Holds A [0,2,3,5,9,11,23,31,32] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(9,3),(9,4),(3,7),(9,2),(5,7),(2,4),(3,3),(0,4),(11,11),(2,2),(33,1),(35,1),(37,1),(39,1),(5,10),(3,7),(9,2),(5,7),(2,4),(0,2)] (by decide)

private theorem case33node21 : ¬Holds A [0,2,3,5,9,23,31,32] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case33node20 hf hb hp avoid) (no_children A))
    [(2,4),(3,3),(0,4),(5,10),(2,2),(5,5),(5,10),(0,2),(2,8),(5,2),(2,2),(0,0),(2,2)] (by decide)

private theorem case33node22 : ¬Holds A [0,2,3,5,31,32] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (add_child (case33node21 hf hb hp avoid) (no_children A))
    [(0,17),(5,14),(5,14),(13,10),(0,13),(21,6),(0,6),(30,2),(2,4),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(3,15),(5,14),(0,6),(2,4),(0,4),(2,2),(0,0),(2,4)] (by decide)

private theorem case33node23 : ¬Holds A [0,2,3,5,32] := by
  exact hinted_branch hf hb (hp 31 (by decide)) (add_child (case33node19 hf hb hp avoid) (add_child (case33node22 hf hb hp avoid) (no_children A)))
    [(1,0),(33,1),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(0,0),(33,1),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1)] (by decide)

private theorem case33node24 : ¬Holds A [0,2,3,8,12,32] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(2,7),(8,5),(8,5),(2,10),(8,3),(0,13),(20,7),(2,6),(0,4),(2,4),(34,1),(36,1),(38,1),(40,1),(42,1),(3,6),(8,3),(2,16),(6,3),(2,2),(8,13),(2,6)] (by decide)

private theorem case33node25 : ¬Holds A [0,2,3,32] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case33node23 hf hb hp avoid) (add_child (case33node24 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case33node26 : ¬Holds A [0,32] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case33node15 hf hb hp avoid) (add_child (case33node25 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case33node27 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 32 (by decide)) (add_child (case33node26 hf hb hp avoid) (no_children A))
    [(0,0),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(33,1),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1)] (by decide)

private theorem case33node28 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case33node27 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified33 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 33))
    (hp : ∀ x<33, Protected A x) : ∃ s∈boundaryCatalog 33, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case33node28 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 34)) (hp : ∀ x<34, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 34, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case34node0 : ¬Holds A [0,1,18,30,31,33] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (no_children A)
    [(0,2),(3,16),(6,13),(3,16)] (by decide)

private theorem case34node1 : ¬Holds A [0,1,4,11,25,30,31,33] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(0,16),(11,4),(13,7),(4,8),(19,7),(20,6),(27,4),(29,2),(1,4),(1,6),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(1,13),(17,9),(4,8),(1,4),(0,6),(1,11),(0,5)] (by decide)

private theorem case34node2 : ¬Holds A [0,1,30,31,33] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (add_child (case34node0 hf hb hp avoid) (add_child (case34node1 hf hb hp avoid) (no_children A)))
    [(0,0),(1,17),(1,16),(15,10),(22,5),(23,6),(0,13),(30,2),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(1,16),(1,16),(12,10),(14,9),(13,11),(0,7),(1,0),(0,2),(27,4)] (by decide)

private theorem case34node3 : ¬Holds A [0,1,3,7,9,32,33] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(3,7),(0,8),(9,5),(0,10),(7,3),(0,11),(21,7),(7,2),(31,2),(0,4),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(1,7),(7,3),(0,10),(7,3),(1,3),(9,13),(7,2)] (by decide)

private theorem case34node4 : ¬Holds A [0,1,3,9,13,32,33] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(3,7),(9,5),(9,5),(0,10),(9,3),(0,11),(21,7),(3,6),(31,2),(0,4),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(0,17),(9,3),(0,10),(7,3),(1,3),(9,13),(3,6)] (by decide)

private theorem case34node5 : ¬Holds A [0,1,3,9,32,33] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case34node3 hf hb hp avoid) (add_child (case34node4 hf hb hp avoid) (no_children A)))
    [(1,3),(0,4),(0,0),(0,2),(1,0),(3,7),(0,4),(0,0)] (by decide)

private theorem case34node6 : ¬Holds A [0,1,3,9,12,32,33] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(9,5),(0,10),(3,9),(0,11),(21,7),(12,11),(31,2),(0,4),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(12,2),(11,2),(0,10),(7,3),(1,3),(3,10),(12,11)] (by decide)

private theorem case34node7 : ¬Holds A [0,1,3,32,33] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case34node5 hf hb hp avoid) (add_child (case34node6 hf hb hp avoid) (no_children A)))
    [(0,4),(1,3),(0,5),(1,0),(0,2),(0,17),(3,16),(3,2),(0,2),(0,0)] (by decide)

private theorem case34node8 : ¬Holds A [0,1,3,4,15,32,33] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(0,17),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case34node9 : ¬Holds A [0,1,3,4,32,33] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case34node8 hf hb hp avoid) (no_children A))
    [(0,0),(0,17),(1,17),(3,10),(3,9),(0,11),(21,7),(0,5),(31,2),(0,4),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(0,17),(1,17),(0,10),(1,4),(3,2),(9,13),(0,5)] (by decide)

private theorem case34node10 : ¬Holds A [0,1,4,6,9,22,30,32,33] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (no_children A)
    [(4,2),(1,4),(0,4),(0,2),(4,10),(0,16),(0,4),(0,4)] (by decide)

private theorem case34node11 : ¬Holds A [0,1,4,6,9,32,33] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (add_child (case34node10 hf hb hp avoid) (no_children A))
    [(4,6),(0,17),(6,4),(1,6),(0,10),(6,14),(4,3),(1,4),(0,0),(4,2),(34,1),(36,1),(38,1),(40,1),(42,1),(6,4),(6,4),(4,3),(0,10),(6,14),(0,2),(1,4)] (by decide)

private theorem case34node12 : ¬Holds A [0,1,4,6,32,33] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case34node11 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case34node13 : ¬Holds A [0,1,32,33] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case34node7 hf hb hp avoid) (add_child (case34node9 hf hb hp avoid) (add_child (case34node12 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case34node14 : ¬Holds A [0,1,33] := by
  exact hinted_branch hf hb (hp 32 (by decide)) (add_child (case34node2 hf hb hp avoid) (add_child (case34node13 hf hb hp avoid) (no_children A)))
    [(1,0),(34,1),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(0,0),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1)] (by decide)

private theorem case34node15 : ¬Holds A [0,2,3,5,9,33] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(3,7),(2,8),(5,5),(0,10),(3,9),(0,6),(21,7),(2,4),(3,3),(0,4),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(5,5),(9,3),(0,10),(3,3),(0,6),(9,13),(0,2)] (by decide)

private theorem case34node16 : ¬Holds A [0,2,3,5,9,12,33] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(5,5),(0,10),(5,8),(0,6),(21,7),(2,4),(3,3),(0,4),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(12,2),(11,2),(0,10),(3,3),(0,6),(3,10),(0,2)] (by decide)

private theorem case34node17 : ¬Holds A [0,2,3,5,33] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case34node15 hf hb hp avoid) (add_child (case34node16 hf hb hp avoid) (no_children A)))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(3,16),(2,2),(2,2),(0,0)] (by decide)

private theorem case34node18 : ¬Holds A [0,2,3,8,9,11,12,33] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(11,2),(0,10),(3,9),(8,2),(21,7),(2,11),(7,2),(0,4),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(11,2),(11,2),(0,10),(7,2),(8,2),(3,10),(0,2)] (by decide)

private theorem case34node19 : ¬Holds A [0,2,3,8,11,12,33] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case34node18 hf hb hp avoid) (no_children A))
    [(0,4),(3,3),(2,2),(0,0),(10,2),(0,2),(3,16),(2,2),(2,2),(0,0)] (by decide)

private theorem case34node20 : ¬Holds A [0,2,3,8,12,33] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case34node19 hf hb hp avoid) (no_children A))
    [(2,4),(2,2),(7,2),(0,0),(0,2),(8,3),(2,2),(0,2)] (by decide)

private theorem case34node21 : ¬Holds A [0,2,3,33] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case34node17 hf hb hp avoid) (add_child (case34node20 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case34node22 : ¬Holds A [0,33] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case34node14 hf hb hp avoid) (add_child (case34node21 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case34node23 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 33 (by decide)) (add_child (case34node22 hf hb hp avoid) (no_children A))
    [(0,0),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1)] (by decide)

private theorem case34node24 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case34node23 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified34 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 34))
    (hp : ∀ x<34, Protected A x) : ∃ s∈boundaryCatalog 34, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case34node24 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 35)) (hp : ∀ x<35, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 35, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case35node0 : ¬Holds A [0,1,22,26,31,32,34] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (no_children A)
    [(21,6),(20,4),(19,4),(22,3),(26,4),(1,16),(31,2),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(20,7),(0,18),(22,3),(13,10),(0,12),(22,6),(28,4),(26,4),(30,2),(0,12)] (by decide)

private theorem case35node1 : ¬Holds A [0,1,19,29,31,32,34] := by
  exact hinted_branch hf hb (hp 28 (by decide)) (no_children A)
    [(28,4),(29,2),(29,2),(19,7),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(27,3),(29,2),(19,4),(19,6),(31,2),(16,4),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1)] (by decide)

private theorem case35node2 : ¬Holds A [0,1,18,20,21,29,31,32,34] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (no_children A)
    [(4,15),(1,3),(0,2),(0,11),(8,13),(0,2),(0,2)] (by decide)

private theorem case35node3 : ¬Holds A [0,1,29,31,32,34] := by
  exact hinted_branch hf hb (hp 19 (by decide)) (add_child (case35node1 hf hb hp avoid) (add_child (case35node2 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0),(17,7),(16,10),(27,3),(24,6),(1,13),(31,2),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(0,18),(1,15),(13,10),(15,9),(24,6),(1,7),(26,4),(27,3),(28,4)] (by decide)

private theorem case35node4 : ¬Holds A [0,1,31,32,34] := by
  exact hinted_branch hf hb (hp 30 (by decide)) (add_child (case35node0 hf hb hp avoid) (add_child (case35node3 hf hb hp avoid) (no_children A)))
    [(30,2),(1,0),(28,4),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(28,4),(28,4),(31,2),(0,0),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1)] (by decide)

private theorem case35node5 : ¬Holds A [0,1,3,4,9,13,33,34] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(3,7),(9,5),(9,5),(0,10),(9,3),(0,11),(21,7),(0,5),(1,4),(0,4),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(4,6),(9,3),(0,10),(7,3),(3,2),(9,13),(0,5)] (by decide)

private theorem case35node6 : ¬Holds A [0,1,3,4,10,15,33,34] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case35node7 : ¬Holds A [0,1,3,4,33,34] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case35node5 hf hb hp avoid) (add_child (case35node6 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case35node8 : ¬Holds A [0,1,3,7,9,10,12,33,34] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(10,3),(7,4),(0,10),(9,2),(0,11),(21,7),(7,2),(1,12),(0,4),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(12,2),(9,2),(0,10),(9,2),(1,3),(3,10),(7,2)] (by decide)

private theorem case35node9 : ¬Holds A [0,1,3,7,9,10,33,34] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (add_child (case35node8 hf hb hp avoid) (no_children A))
    [(9,2),(7,4),(7,4),(7,2),(3,7),(0,4),(1,3),(1,4),(1,10),(0,2),(9,13),(10,13),(0,0),(7,4),(7,2),(3,7),(0,4)] (by decide)

private theorem case35node10 : ¬Holds A [0,1,3,7,10,33,34] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case35node9 hf hb hp avoid) (add_child (case35node8 hf hb hp avoid) (no_children A)))
    [(0,4),(1,3),(1,4),(1,0),(0,2),(3,5),(3,16),(3,2),(0,2),(0,0)] (by decide)

private theorem case35node11 : ¬Holds A [0,1,3,7,8,12,33,34] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(6,2),(1,3),(8,3),(7,2),(0,2),(3,5),(3,16),(3,2),(0,2),(7,2)] (by decide)

private theorem case35node12 : ¬Holds A [0,1,3,8,12,33,34] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case35node11 hf hb hp avoid) (no_children A))
    [(1,3),(6,2),(7,2),(0,2),(3,6),(8,3),(4,3),(0,0)] (by decide)

private theorem case35node13 : ¬Holds A [0,1,3,33,34] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case35node7 hf hb hp avoid) (add_child (case35node10 hf hb hp avoid) (add_child (case35node12 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case35node14 : ¬Holds A [0,1,4,6,9,15,27,33,34] := by
  exact hinted_branch hf hb (hp 30 (by decide)) (no_children A)
    [(27,4),(31,2),(32,2),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(27,2),(26,2),(6,10),(4,12),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1)] (by decide)

private theorem case35node15 : ¬Holds A [0,1,4,6,9,33,34] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (add_child (case35node14 hf hb hp avoid) (no_children A))
    [(9,13),(6,15),(4,16),(0,10),(25,5),(6,11),(0,0),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(6,15),(1,9),(0,10),(9,5),(1,6),(0,0),(1,4),(4,2),(0,4),(1,6)] (by decide)

private theorem case35node16 : ¬Holds A [0,1,4,6,33,34] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case35node15 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case35node17 : ¬Holds A [0,1,33,34] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case35node13 hf hb hp avoid) (add_child (case35node7 hf hb hp avoid) (add_child (case35node16 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case35node18 : ¬Holds A [0,1,34] := by
  exact hinted_branch hf hb (hp 33 (by decide)) (add_child (case35node4 hf hb hp avoid) (add_child (case35node17 hf hb hp avoid) (no_children A)))
    [(1,0),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(0,0),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1)] (by decide)

private theorem case35node19 : ¬Holds A [0,2,3,5,9,11,12,34] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(11,2),(0,10),(5,8),(9,2),(3,10),(2,4),(3,3),(0,4),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(11,2),(11,2),(0,10),(3,3),(9,2),(3,10),(0,2)] (by decide)

private theorem case35node20 : ¬Holds A [0,2,3,5,9,20,30,34] := by
  exact hinted_branch hf hb (hp 17 (by decide)) (no_children A)
    [(0,18),(18,2),(19,2),(5,10),(5,5),(20,8),(2,10),(0,6),(20,6),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(16,3),(5,5),(2,10),(5,5),(3,3),(2,10),(0,6),(0,2)] (by decide)

private theorem case35node21 : ¬Holds A [0,2,3,5,9,34] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case35node19 hf hb hp avoid) (add_child (case35node20 hf hb hp avoid) (no_children A)))
    [(0,6),(0,0),(2,4),(3,3),(0,4),(3,7),(2,2),(0,18),(18,9),(0,2),(1,0),(2,4),(0,4),(2,2),(0,4),(3,7)] (by decide)

private theorem case35node22 : ¬Holds A [0,2,3,5,9,12,34] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(5,5),(0,10),(5,8),(0,6),(3,10),(2,4),(3,3),(0,4),(35,1),(37,1),(39,1),(41,1),(43,1),(45,1),(12,2),(11,2),(0,10),(3,3),(0,6),(3,10),(0,2)] (by decide)

private theorem case35node23 : ¬Holds A [0,2,3,5,34] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case35node21 hf hb hp avoid) (add_child (case35node22 hf hb hp avoid) (no_children A)))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(2,17),(2,2),(2,2),(0,0)] (by decide)

private theorem case35node24 : ¬Holds A [0,2,3,8,12,34] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(3,6),(2,7),(0,18),(8,3),(3,10),(12,12),(2,6),(0,4),(2,4),(2,2),(12,12),(35,1),(37,1),(39,1),(8,4),(9,4),(8,3),(2,4),(2,17),(0,2)] (by decide)

private theorem case35node25 : ¬Holds A [0,2,3,34] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case35node23 hf hb hp avoid) (add_child (case35node24 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case35node26 : ¬Holds A [0,34] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case35node18 hf hb hp avoid) (add_child (case35node25 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case35node27 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 34 (by decide)) (add_child (case35node26 hf hb hp avoid) (no_children A))
    [(0,0),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1)] (by decide)

private theorem case35node28 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case35node27 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified35 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 35))
    (hp : ∀ x<35, Protected A x) : ∃ s∈boundaryCatalog 35, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case35node28 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 36)) (hp : ∀ x<36, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 36, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case36node0 : ¬Holds A [0,1,23,27,32,33,35] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (no_children A)
    [(11,13),(13,11),(13,11),(14,10),(15,5),(21,7),(1,17),(23,3),(19,5),(0,2),(31,2),(22,6),(1,12),(1,7),(5,10),(7,9),(0,17)] (by decide)

private theorem case36node1 : ¬Holds A [0,1,30,32,33,35] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (no_children A)
    [(1,18),(1,17),(0,17),(15,10),(22,5),(28,3),(0,13),(25,6),(32,2),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(0,17),(0,17),(12,10),(14,9),(13,11),(0,7),(25,6),(0,2),(27,4)] (by decide)

private theorem case36node2 : ¬Holds A [0,1,32,33,35] := by
  exact hinted_branch hf hb (hp 31 (by decide)) (add_child (case36node0 hf hb hp avoid) (add_child (case36node1 hf hb hp avoid) (no_children A)))
    [(31,2),(1,0),(29,4),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(29,4),(29,4),(32,2),(0,0),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1)] (by decide)

private theorem case36node3 : ¬Holds A [0,1,3,4,9,13,34,35] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(4,6),(3,7),(0,10),(9,3),(0,10),(13,12),(0,5),(1,4),(0,4),(3,2),(13,12),(36,1),(38,1),(40,1),(42,1),(9,4),(10,4),(9,3),(0,4),(4,16),(0,2),(1,4)] (by decide)

private theorem case36node4 : ¬Holds A [0,1,3,4,10,15,34,35] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case36node5 : ¬Holds A [0,1,3,4,34,35] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case36node3 hf hb hp avoid) (add_child (case36node4 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case36node6 : ¬Holds A [0,1,3,7,10,16,34,35] := by
  exact hinted_branch hf hb (hp 33 (by decide)) (no_children A)
    [(33,2),(0,17),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(1,16),(3,14),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1)] (by decide)

private theorem case36node7 : ¬Holds A [0,1,3,7,10,34,35] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (add_child (case36node6 hf hb hp avoid) (no_children A))
    [(7,4),(10,3),(3,5),(1,10),(3,8),(1,18),(1,10),(0,4),(1,3),(1,4),(33,2),(0,2),(37,1),(39,1),(10,2),(9,2),(0,0),(1,3),(1,18),(1,10)] (by decide)

private theorem case36node8 : ¬Holds A [0,1,3,8,12,34,35] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(3,6),(1,8),(1,8),(8,3),(1,9),(1,12),(3,17),(0,4),(1,3),(0,5),(33,2),(0,2),(37,1),(39,1),(8,4),(9,4),(8,3),(1,3),(1,18),(3,17)] (by decide)

private theorem case36node9 : ¬Holds A [0,1,3,34,35] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case36node5 hf hb hp avoid) (add_child (case36node7 hf hb hp avoid) (add_child (case36node8 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case36node10 : ¬Holds A [0,1,4,6,9,10,13,34,35] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(6,5),(10,4),(6,4),(9,2),(0,10),(1,10),(8,2),(1,4),(4,10),(4,2),(13,12),(36,1),(38,1),(40,1),(42,1),(6,4),(6,4),(8,2),(0,10),(1,10),(0,2),(1,4)] (by decide)

private theorem case36node11 : ¬Holds A [0,1,4,6,9,10,34,35] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (add_child (case36node10 hf hb hp avoid) (no_children A))
    [(0,0),(10,3),(9,2),(4,7),(1,9),(8,2),(1,4),(20,8),(4,2),(10,13),(33,2),(0,2),(37,1),(39,1),(9,2),(9,2),(1,4),(4,2),(8,2),(1,4)] (by decide)

private theorem case36node12 : ¬Holds A [0,1,4,6,9,34,35] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case36node11 hf hb hp avoid) (no_children A))
    [(0,0),(6,4),(4,3),(1,4),(4,6),(4,2),(9,14),(0,4),(0,2),(4,16),(6,15),(4,3),(4,3),(1,4),(0,2),(4,2)] (by decide)

private theorem case36node13 : ¬Holds A [0,1,4,6,34,35] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case36node12 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case36node14 : ¬Holds A [0,1,34,35] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case36node9 hf hb hp avoid) (add_child (case36node5 hf hb hp avoid) (add_child (case36node13 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case36node15 : ¬Holds A [0,1,35] := by
  exact hinted_branch hf hb (hp 34 (by decide)) (add_child (case36node2 hf hb hp avoid) (add_child (case36node14 hf hb hp avoid) (no_children A)))
    [(1,0),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(0,0),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1)] (by decide)

private theorem case36node16 : ¬Holds A [0,2,3,5,32,33,35] := by
  exact hinted_branch hf hb (hp 20 (by decide)) (no_children A)
    [(5,16),(5,15),(3,16),(17,10),(24,5),(25,6),(2,13),(32,2),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(5,15),(3,16),(5,10),(16,9),(0,6),(2,4),(0,4),(2,2),(29,4),(0,6)] (by decide)

private theorem case36node17 : ¬Holds A [0,2,3,5,34,35] := by
  exact hinted_branch hf hb (hp 17 (by decide)) (no_children A)
    [(0,18),(2,17),(3,17),(5,10),(5,9),(2,11),(23,7),(0,6),(33,2),(2,4),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(2,17),(3,17),(2,10),(5,5),(3,3),(11,13),(0,6),(0,2)] (by decide)

private theorem case36node18 : ¬Holds A [0,2,3,5,35] := by
  exact hinted_branch hf hb (hp 34 (by decide)) (add_child (case36node16 hf hb hp avoid) (add_child (case36node17 hf hb hp avoid) (no_children A)))
    [(1,0),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(0,0),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1)] (by decide)

private theorem case36node19 : ¬Holds A [0,2,3,8,11,12,35] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(8,5),(12,4),(8,4),(11,2),(2,10),(3,10),(10,2),(11,13),(0,13),(3,5),(36,1),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(8,4),(8,4),(10,2),(2,10),(0,4),(2,2),(11,13),(0,13)] (by decide)

private theorem case36node20 : ¬Holds A [0,2,3,8,12,35] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case36node19 hf hb hp avoid) (no_children A))
    [(2,4),(2,2),(7,2),(0,0),(0,2),(8,3),(2,2),(0,2)] (by decide)

private theorem case36node21 : ¬Holds A [0,2,3,35] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case36node18 hf hb hp avoid) (add_child (case36node20 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case36node22 : ¬Holds A [0,35] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case36node15 hf hb hp avoid) (add_child (case36node21 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case36node23 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 35 (by decide)) (add_child (case36node22 hf hb hp avoid) (no_children A))
    [(0,0),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1)] (by decide)

private theorem case36node24 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case36node23 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified36 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 36))
    (hp : ∀ x<36, Protected A x) : ∃ s∈boundaryCatalog 36, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case36node24 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

theorem lengths_25_36 {A : ℕ → Prop} {n : ℕ} (hl : 25≤n) (hu : n≤36)
    (hf : NoThree A) (hb : Between A (some n)) (hp : ∀ x<n, Protected A x) :
    ∃ s∈boundaryCatalog n, ∀ x, A x ↔ x∈s := by
  interval_cases n
  · exact certified25 hf hb hp
  · exact certified26 hf hb hp
  · exact certified27 hf hb hp
  · exact certified28 hf hb hp
  · exact certified29 hf hb hp
  · exact certified30 hf hb hp
  · exact certified31 hf hb hp
  · exact certified32 hf hb hp
  · exact certified33 hf hb hp
  · exact certified34 hf hb hp
  · exact certified35 hf hb hp
  · exact certified36 hf hb hp
end LTS142.Boundary
