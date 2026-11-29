import BoundaryList

namespace LTS142.Boundary

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option Elab.async false

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 37)) (hp : ∀ x<37, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 37, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case37node0 : ¬Holds A [0,1,21,24,28,33,34,36] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(6,16),(8,14),(0,5),(3,10),(0,2),(11,6),(18,4),(1,4),(0,2),(9,13)] (by decide)

private theorem case37node1 : ¬Holds A [0,1,24,28,33,34,36] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (add_child (case37node0 hf hb hp avoid) (no_children A))
    [(0,0),(22,2),(23,2),(18,10),(25,5),(24,3),(15,10),(33,2),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(20,3),(23,6),(15,10),(17,9),(24,3),(15,10),(0,8),(24,6),(30,4),(28,4)] (by decide)

private theorem case37node2 : ¬Holds A [0,1,3,8,12,19,31,33,34,36] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (no_children A)
    [(1,3),(6,2),(7,2),(0,2),(3,6),(8,3),(4,3),(7,13)] (by decide)

private theorem case37node3 : ¬Holds A [0,1,3,19,31,33,34,36] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case37node2 hf hb hp avoid) (no_children A))
    [(4,16),(1,3),(0,2),(1,10),(0,0),(0,2),(0,2)] (by decide)

private theorem case37node4 : ¬Holds A [0,1,19,31,33,34,36] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case37node3 hf hb hp avoid) (no_children A))
    [(0,2),(4,16),(4,16),(0,0)] (by decide)

private theorem case37node5 : ¬Holds A [0,1,3,11,27,31,33,34,36] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (no_children A)
    [(1,3),(0,4),(7,3),(0,2),(9,3),(3,13),(0,4),(3,5)] (by decide)

private theorem case37node6 : ¬Holds A [0,1,31,33,34,36] := by
  exact hinted_branch hf hb (hp 19 (by decide)) (add_child (case37node4 hf hb hp avoid) (add_child (case37node5 hf hb hp avoid) (no_children A)))
    [(0,0),(0,19),(1,17),(16,10),(23,5),(29,3),(1,13),(26,6),(33,2),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(1,17),(1,17),(13,10),(15,9),(14,11),(1,7),(26,6),(1,0),(28,4)] (by decide)

private theorem case37node7 : ¬Holds A [0,1,33,34,36] := by
  exact hinted_branch hf hb (hp 32 (by decide)) (add_child (case37node1 hf hb hp avoid) (add_child (case37node6 hf hb hp avoid) (no_children A)))
    [(32,2),(1,0),(30,4),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(30,4),(30,4),(33,2),(0,0),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1)] (by decide)

private theorem case37node8 : ¬Holds A [0,1,3,4,9,13,35,36] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(4,6),(3,7),(0,10),(9,3),(0,10),(13,12),(0,5),(1,4),(0,4),(3,2),(34,2),(1,13),(38,1),(40,1),(42,1),(9,4),(10,4),(9,3),(0,4),(3,17),(0,2),(1,4)] (by decide)

private theorem case37node9 : ¬Holds A [0,1,3,4,10,15,35,36] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case37node10 : ¬Holds A [0,1,3,4,35,36] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case37node8 hf hb hp avoid) (add_child (case37node9 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case37node11 : ¬Holds A [0,1,3,7,10,16,35,36] := by
  exact hinted_branch hf hb (hp 25 (by decide)) (no_children A)
    [(7,10),(16,11),(23,7),(10,7),(3,14),(0,11),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(16,11),(10,14),(16,4),(3,8),(10,6),(7,4),(3,5),(3,8),(34,2),(1,3),(0,8),(37,1)] (by decide)

private theorem case37node12 : ¬Holds A [0,1,3,7,10,35,36] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (add_child (case37node11 hf hb hp avoid) (no_children A))
    [(7,4),(10,3),(3,5),(1,10),(3,8),(10,14),(1,10),(0,4),(1,3),(1,4),(10,14),(0,2),(37,1),(39,1),(10,2),(9,2),(0,0),(1,3),(1,18),(1,10)] (by decide)

private theorem case37node13 : ¬Holds A [0,1,3,8,12,35,36] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(3,6),(1,8),(1,8),(8,3),(1,9),(1,12),(3,17),(0,4),(1,3),(0,5),(1,12),(0,2),(37,1),(39,1),(8,4),(9,4),(8,3),(1,3),(1,18),(3,17)] (by decide)

private theorem case37node14 : ¬Holds A [0,1,3,35,36] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case37node10 hf hb hp avoid) (add_child (case37node12 hf hb hp avoid) (add_child (case37node13 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case37node15 : ¬Holds A [0,1,4,6,9,10,13,35,36] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(6,5),(10,4),(6,4),(9,2),(0,10),(1,10),(8,2),(1,4),(4,10),(4,2),(34,2),(0,4),(38,1),(40,1),(42,1),(6,4),(6,4),(8,2),(0,10),(1,10),(0,2),(1,4)] (by decide)

private theorem case37node16 : ¬Holds A [0,1,4,6,9,13,35,36] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case37node15 hf hb hp avoid) (no_children A))
    [(4,3),(1,4),(6,4),(4,2),(6,4),(0,4),(0,2),(4,10),(13,12),(1,4),(0,0),(0,2),(6,4)] (by decide)

private theorem case37node17 : ¬Holds A [0,1,4,6,9,35,36] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (add_child (case37node16 hf hb hp avoid) (no_children A))
    [(0,0),(6,4),(1,6),(4,7),(1,9),(4,3),(1,4),(4,17),(4,2),(9,14),(0,4),(0,2),(37,1),(39,1),(6,4),(1,6),(1,4),(4,2),(4,3),(1,4)] (by decide)

private theorem case37node18 : ¬Holds A [0,1,4,6,35,36] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case37node17 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case37node19 : ¬Holds A [0,1,35,36] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case37node14 hf hb hp avoid) (add_child (case37node10 hf hb hp avoid) (add_child (case37node18 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case37node20 : ¬Holds A [0,1,36] := by
  exact hinted_branch hf hb (hp 35 (by decide)) (add_child (case37node7 hf hb hp avoid) (add_child (case37node19 hf hb hp avoid) (no_children A)))
    [(1,0),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(0,0),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1)] (by decide)

private theorem case37node21 : ¬Holds A [0,2,3,5,9,20,21,27,30,36] := by
  exact hinted_branch hf hb (hp 19 (by decide)) (no_children A)
    [(19,2),(0,10),(17,4),(20,2),(3,7),(21,4),(5,5),(27,4),(2,10),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(0,10),(3,7),(20,2),(3,7),(21,4),(3,3),(3,10),(2,10),(0,2)] (by decide)

private theorem case37node22 : ¬Holds A [0,2,3,5,9,21,27,36] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case37node21 hf hb hp avoid) (no_children A))
    [(0,6),(3,10),(2,4),(3,3),(0,4),(3,7),(2,2),(21,4),(0,10),(0,2),(0,0),(2,4),(0,4),(2,2),(0,4),(3,7)] (by decide)

private theorem case37node23 : ¬Holds A [0,2,3,5,9,25,27,35,36] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(2,8),(3,7),(0,10),(19,4),(0,13),(25,2),(22,4),(23,3),(2,4),(34,2),(25,2),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(3,7),(0,10),(5,5),(2,4),(0,4),(2,2),(23,3),(2,4)] (by decide)

private theorem case37node24 : ¬Holds A [0,2,3,5,9,27,36] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case37node22 hf hb hp avoid) (add_child (case37node23 hf hb hp avoid) (no_children A)))
    [(3,7),(2,8),(5,5),(0,10),(19,5),(0,6),(0,0),(2,4),(3,3),(0,4),(1,0),(37,1),(39,1),(41,1),(43,1),(45,1),(5,5),(9,3),(0,10),(3,3),(0,6),(0,0),(0,2)] (by decide)

private theorem case37node25 : ¬Holds A [0,2,3,5,9,11,12,23,25,32,33,36] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(11,2),(21,3),(5,8),(9,2),(21,3),(2,4),(31,2),(23,2),(11,13),(37,1),(39,1),(41,1),(43,1),(45,1),(11,2),(11,2),(11,8),(3,3),(9,2),(21,3),(0,2)] (by decide)

private theorem case37node26 : ¬Holds A [0,2,3,5,9,11,12,25,32,36] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (add_child (case37node25 hf hb hp avoid) (no_children A))
    [(11,2),(9,4),(9,4),(9,2),(17,5),(2,4),(3,3),(0,4),(21,5),(2,2),(0,0),(0,13),(37,1),(39,1),(3,12),(9,4),(9,2),(5,7),(2,4),(0,2)] (by decide)

private theorem case37node27 : ¬Holds A [0,2,3,5,9,11,25,32,36] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case37node26 hf hb hp avoid) (no_children A))
    [(9,2),(0,0),(2,4),(3,3),(0,4),(15,6),(2,2),(5,7),(11,8),(0,2),(20,6),(2,4),(0,4),(2,2),(0,4),(3,7)] (by decide)

private theorem case37node28 : ¬Holds A [0,2,3,5,9,36] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (add_child (case37node24 hf hb hp avoid) (add_child (case37node27 hf hb hp avoid) (no_children A)))
    [(0,10),(2,18),(2,8),(3,7),(2,13),(5,5),(24,7),(1,0),(0,6),(0,0),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(2,8),(2,8),(9,4),(0,6),(2,4),(0,4),(2,2),(0,6),(0,0)] (by decide)

private theorem case37node29 : ¬Holds A [0,2,3,5,9,12,25,35,36] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (no_children A)
    [(3,10),(2,11),(5,8),(12,7),(9,9),(26,6),(9,4),(3,12),(37,1),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(19,4),(5,8),(9,4),(5,5),(2,8),(9,4),(3,3),(5,5),(25,6),(0,2)] (by decide)

private theorem case37node30 : ¬Holds A [0,2,3,5,9,12,36] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case37node29 hf hb hp avoid) (no_children A))
    [(9,4),(12,3),(5,5),(0,10),(5,8),(0,6),(3,10),(2,4),(3,3),(0,4),(0,0),(37,1),(39,1),(41,1),(43,1),(45,1),(12,2),(11,2),(0,10),(3,3),(0,6),(3,10),(0,2)] (by decide)

private theorem case37node31 : ¬Holds A [0,2,3,5,36] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case37node28 hf hb hp avoid) (add_child (case37node30 hf hb hp avoid) (no_children A)))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(0,19),(2,2),(2,2),(0,0)] (by decide)

private theorem case37node32 : ¬Holds A [0,2,3,8,9,11,12,36] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(11,2),(0,10),(3,9),(8,2),(3,10),(22,8),(7,2),(0,4),(2,4),(37,1),(39,1),(41,1),(43,1),(45,1),(11,2),(11,2),(0,10),(7,2),(8,2),(3,10),(0,2)] (by decide)

private theorem case37node33 : ¬Holds A [0,2,3,8,11,12,36] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case37node32 hf hb hp avoid) (no_children A))
    [(0,4),(3,3),(2,2),(0,0),(10,2),(0,2),(0,19),(2,2),(2,2),(0,0)] (by decide)

private theorem case37node34 : ¬Holds A [0,2,3,8,12,36] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case37node33 hf hb hp avoid) (no_children A))
    [(2,4),(2,2),(7,2),(0,0),(0,2),(8,3),(2,2),(0,2)] (by decide)

private theorem case37node35 : ¬Holds A [0,2,3,36] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case37node31 hf hb hp avoid) (add_child (case37node34 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case37node36 : ¬Holds A [0,36] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case37node20 hf hb hp avoid) (add_child (case37node35 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case37node37 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 36 (by decide)) (add_child (case37node36 hf hb hp avoid) (no_children A))
    [(0,0),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1)] (by decide)

private theorem case37node38 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case37node37 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified37 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 37))
    (hp : ∀ x<37, Protected A x) : ∃ s∈boundaryCatalog 37, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case37node38 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 38)) (hp : ∀ x<38, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 38, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case38node0 : ¬Holds A [0,1,25,29,34,35,37] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (no_children A)
    [(21,5),(23,7),(23,7),(25,3),(0,18),(31,4),(33,2),(0,15),(1,13),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(19,4),(17,7),(24,6),(1,13),(16,10),(25,3),(0,8),(1,13),(25,6),(31,4)] (by decide)

private theorem case38node1 : ¬Holds A [0,1,8,24,32,34,35,37] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (no_children A)
    [(11,14),(8,3),(1,8),(14,11),(1,8),(0,9),(0,18),(0,5),(27,6),(0,2),(31,4),(32,2),(8,2),(7,2),(14,11),(1,8),(0,9)] (by decide)

private theorem case38node2 : ¬Holds A [0,1,7,25,32,34,35,37] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (no_children A)
    [(7,15),(7,16),(1,19),(27,6),(29,4),(31,4),(32,2),(0,8),(29,4),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(19,4),(0,18),(18,8),(1,7),(7,10),(27,6),(0,8),(29,4),(30,3),(31,4)] (by decide)

private theorem case38node3 : ¬Holds A [0,1,32,34,35,37] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (add_child (case38node1 hf hb hp avoid) (add_child (case38node2 hf hb hp avoid) (no_children A)))
    [(0,17),(0,18),(1,18),(1,19),(0,13),(1,11),(22,7),(30,3),(0,0),(1,0),(34,2),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(0,18),(1,18),(1,10),(8,13),(1,6),(10,13),(0,2),(0,0)] (by decide)

private theorem case38node4 : ¬Holds A [0,1,34,35,37] := by
  exact hinted_branch hf hb (hp 33 (by decide)) (add_child (case38node0 hf hb hp avoid) (add_child (case38node3 hf hb hp avoid) (no_children A)))
    [(33,2),(1,0),(31,4),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(31,4),(31,4),(34,2),(0,0),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1)] (by decide)

private theorem case38node5 : ¬Holds A [0,1,3,4,9,10,13,36,37] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(10,4),(13,3),(10,5),(1,10),(4,9),(9,2),(4,10),(23,8),(8,2),(1,4),(0,4),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(13,2),(12,2),(1,10),(8,2),(9,2),(4,10),(0,2),(8,2)] (by decide)

private theorem case38node6 : ¬Holds A [0,1,3,4,9,13,36,37] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case38node5 hf hb hp avoid) (no_children A))
    [(1,4),(4,3),(3,2),(0,0),(9,3),(0,2),(1,19),(4,6),(3,2),(3,2),(0,0)] (by decide)

private theorem case38node7 : ¬Holds A [0,1,3,4,10,15,36,37] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case38node8 : ¬Holds A [0,1,3,4,36,37] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case38node6 hf hb hp avoid) (add_child (case38node7 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case38node9 : ¬Holds A [0,1,3,7,9,10,12,36,37] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(10,3),(7,4),(0,10),(9,2),(0,11),(3,10),(7,2),(1,12),(0,4),(35,2),(1,4),(39,1),(41,1),(43,1),(45,1),(12,2),(9,2),(0,10),(9,2),(1,3),(3,10),(7,2)] (by decide)

private theorem case38node10 : ¬Holds A [0,1,3,7,9,10,21,31,36,37] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(7,4),(10,3),(9,2),(1,10),(3,8),(7,2),(19,7),(0,4),(1,3),(1,4),(9,13),(0,2),(25,7),(39,1),(9,2),(9,2),(1,16),(1,3),(7,2),(1,10)] (by decide)

private theorem case38node11 : ¬Holds A [0,1,3,7,9,10,36,37] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (add_child (case38node9 hf hb hp avoid) (add_child (case38node10 hf hb hp avoid) (no_children A)))
    [(9,2),(7,4),(7,4),(7,2),(3,7),(0,4),(1,3),(1,4),(1,10),(0,2),(1,0),(7,16),(0,0),(7,4),(7,2),(3,7),(0,4)] (by decide)

private theorem case38node12 : ¬Holds A [0,1,3,7,10,36,37] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case38node11 hf hb hp avoid) (add_child (case38node9 hf hb hp avoid) (no_children A)))
    [(0,4),(1,3),(1,4),(1,0),(0,2),(3,5),(0,19),(3,2),(0,2),(0,0)] (by decide)

private theorem case38node13 : ¬Holds A [0,1,3,8,12,36,37] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(1,8),(12,3),(3,6),(3,10),(3,9),(8,3),(3,10),(22,8),(1,12),(0,4),(35,2),(0,5),(39,1),(41,1),(43,1),(45,1),(12,2),(11,2),(0,10),(3,5),(1,3),(3,10),(8,15)] (by decide)

private theorem case38node14 : ¬Holds A [0,1,3,36,37] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case38node8 hf hb hp avoid) (add_child (case38node12 hf hb hp avoid) (add_child (case38node13 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case38node15 : ¬Holds A [0,1,4,6,9,10,13,36,37] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(10,4),(13,3),(6,5),(1,10),(6,4),(9,2),(4,10),(23,8),(8,2),(1,4),(0,14),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(13,2),(12,2),(1,10),(8,2),(9,2),(4,10),(0,2),(8,2)] (by decide)

private theorem case38node16 : ¬Holds A [0,1,4,6,9,13,36,37] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case38node15 hf hb hp avoid) (no_children A))
    [(1,4),(4,3),(4,2),(0,0),(9,3),(0,2),(1,19),(4,6),(4,2),(3,2),(0,0)] (by decide)

private theorem case38node17 : ¬Holds A [0,1,4,6,9,10,15,36,37] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(6,5),(10,4),(6,4),(9,2),(0,10),(1,10),(8,2),(1,4),(0,16),(4,2),(6,10),(0,4),(38,1),(40,1),(42,1),(6,4),(6,4),(8,2),(0,10),(1,10),(0,2),(1,4)] (by decide)

private theorem case38node18 : ¬Holds A [0,1,4,6,9,36,37] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case38node16 hf hb hp avoid) (add_child (case38node17 hf hb hp avoid) (no_children A)))
    [(4,2),(1,4),(0,4),(0,2),(0,0),(1,0),(0,4),(0,4)] (by decide)

private theorem case38node19 : ¬Holds A [0,1,4,6,36,37] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case38node18 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case38node20 : ¬Holds A [0,1,36,37] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case38node14 hf hb hp avoid) (add_child (case38node8 hf hb hp avoid) (add_child (case38node19 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case38node21 : ¬Holds A [0,1,37] := by
  exact hinted_branch hf hb (hp 36 (by decide)) (add_child (case38node4 hf hb hp avoid) (add_child (case38node20 hf hb hp avoid) (no_children A)))
    [(1,0),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(0,0),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1)] (by decide)

private theorem case38node22 : ¬Holds A [0,2,3,5,34,35,37] := by
  exact hinted_branch hf hb (hp 17 (by decide)) (no_children A)
    [(0,18),(2,17),(3,17),(5,10),(5,9),(2,11),(23,7),(31,4),(33,2),(2,4),(3,3),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(2,17),(3,17),(2,10),(5,5),(3,3),(11,13),(0,6),(0,2)] (by decide)

private theorem case38node23 : ¬Holds A [0,2,3,5,9,36,37] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(3,7),(2,8),(5,5),(0,10),(3,9),(0,6),(5,17),(2,4),(3,3),(0,4),(35,2),(2,2),(39,1),(41,1),(43,1),(45,1),(5,5),(9,3),(0,10),(3,3),(0,6),(5,17),(0,2)] (by decide)

private theorem case38node24 : ¬Holds A [0,2,3,5,9,12,36,37] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(5,5),(0,10),(5,8),(0,6),(3,10),(2,4),(3,3),(0,4),(35,2),(2,2),(39,1),(41,1),(43,1),(45,1),(12,2),(11,2),(0,10),(3,3),(0,6),(3,10),(0,2)] (by decide)

private theorem case38node25 : ¬Holds A [0,2,3,5,36,37] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case38node23 hf hb hp avoid) (add_child (case38node24 hf hb hp avoid) (no_children A)))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(0,19),(2,2),(2,2),(0,0)] (by decide)

private theorem case38node26 : ¬Holds A [0,2,3,5,37] := by
  exact hinted_branch hf hb (hp 36 (by decide)) (add_child (case38node22 hf hb hp avoid) (add_child (case38node25 hf hb hp avoid) (no_children A)))
    [(1,0),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(0,0),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1)] (by decide)

private theorem case38node27 : ¬Holds A [0,2,3,8,12,37] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(8,5),(12,4),(2,7),(3,6),(0,13),(3,10),(8,3),(23,8),(0,13),(2,6),(0,4),(38,1),(40,1),(42,1),(44,1),(46,1),(48,1),(2,7),(2,7),(8,3),(3,18),(0,4),(2,2),(9,15),(0,13)] (by decide)

private theorem case38node28 : ¬Holds A [0,2,3,37] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case38node26 hf hb hp avoid) (add_child (case38node27 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case38node29 : ¬Holds A [0,37] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case38node21 hf hb hp avoid) (add_child (case38node28 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case38node30 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 37 (by decide)) (add_child (case38node29 hf hb hp avoid) (no_children A))
    [(0,0),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(38,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1)] (by decide)

private theorem case38node31 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case38node30 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified38 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 38))
    (hp : ∀ x<38, Protected A x) : ∃ s∈boundaryCatalog 38, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case38node31 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 39)) (hp : ∀ x<39, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 39, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case39node0 : ¬Holds A [0,1,26,30,35,36,38] := by
  exact hinted_branch hf hb (hp 22 (by decide)) (no_children A)
    [(22,5),(24,7),(24,7),(26,3),(1,18),(32,4),(34,2),(1,15),(14,13),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(20,4),(18,7),(25,6),(14,13),(17,10),(26,3),(1,8),(14,13),(26,6),(0,2),(30,4)] (by decide)

private theorem case39node1 : ¬Holds A [0,1,3,11,15,16,33,35,36,38] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (no_children A)
    [(3,7),(1,8),(11,3),(0,4),(15,2),(14,2),(11,6),(0,2),(15,2),(18,10),(3,5),(1,3),(0,4),(1,3)] (by decide)

private theorem case39node2 : ¬Holds A [0,1,3,15,33,35,36,38] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case39node1 hf hb hp avoid) (no_children A))
    [(0,4),(1,3),(0,5),(9,4),(0,2),(0,0),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case39node3 : ¬Holds A [0,1,3,13,14,16,33,35,36,38] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (no_children A)
    [(3,6),(7,4),(12,2),(1,3),(12,2),(14,3),(0,2),(13,2),(13,12),(0,4),(0,4),(0,2),(12,2)] (by decide)

private theorem case39node4 : ¬Holds A [0,1,3,33,35,36,38] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case39node2 hf hb hp avoid) (add_child (case39node3 hf hb hp avoid) (no_children A)))
    [(0,0),(1,17),(1,17),(3,10),(3,9),(0,11),(21,7),(22,8),(31,3),(0,4),(1,3),(35,2),(39,1),(41,1),(43,1),(45,1),(1,0),(1,17),(0,10),(3,5),(1,3),(9,13),(8,15)] (by decide)

private theorem case39node5 : ¬Holds A [0,1,3,4,33,35,36,38] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (no_children A)
    [(4,18),(4,17),(3,17),(18,10),(25,5),(31,3),(3,13),(28,6),(35,2),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(3,17),(1,17),(15,10),(17,9),(16,11),(3,7),(1,4),(3,2),(30,4),(31,3)] (by decide)

private theorem case39node6 : ¬Holds A [0,1,4,6,33,35,36,38] := by
  exact hinted_branch hf hb (hp 22 (by decide)) (no_children A)
    [(6,17),(6,16),(4,17),(28,6),(30,4),(32,4),(33,2),(1,15),(30,4),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(6,16),(4,17),(0,20),(14,13),(0,7),(28,6),(4,3),(30,4),(31,3),(0,2),(1,6)] (by decide)

private theorem case39node7 : ¬Holds A [0,1,33,35,36,38] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case39node4 hf hb hp avoid) (add_child (case39node5 hf hb hp avoid) (add_child (case39node6 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case39node8 : ¬Holds A [0,1,35,36,38] := by
  exact hinted_branch hf hb (hp 34 (by decide)) (add_child (case39node0 hf hb hp avoid) (add_child (case39node7 hf hb hp avoid) (no_children A)))
    [(34,2),(1,0),(32,4),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(32,4),(32,4),(35,2),(0,0),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1)] (by decide)

private theorem case39node9 : ¬Holds A [0,1,3,4,9,13,37,38] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(3,7),(9,5),(9,5),(0,10),(9,3),(0,11),(4,18),(0,5),(1,4),(0,4),(3,2),(0,14),(39,1),(41,1),(43,1),(45,1),(4,6),(9,3),(0,10),(7,3),(3,2),(4,18),(0,5)] (by decide)

private theorem case39node10 : ¬Holds A [0,1,3,4,10,15,37,38] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case39node11 : ¬Holds A [0,1,3,4,37,38] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case39node9 hf hb hp avoid) (add_child (case39node10 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case39node12 : ¬Holds A [0,1,3,7,8,10,37,38] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(6,2),(1,3),(1,4),(7,2),(0,2),(3,5),(8,3),(3,2),(0,2),(7,2)] (by decide)

private theorem case39node13 : ¬Holds A [0,1,3,7,9,10,16,30,37,38] := by
  exact hinted_branch hf hb (hp 17 (by decide)) (no_children A)
    [(3,8),(0,10),(3,7),(0,8),(7,4),(10,7),(9,2),(24,8),(7,10),(7,2),(16,12),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(3,7),(7,4),(9,2),(7,4),(10,7),(9,2),(10,15),(7,10)] (by decide)

private theorem case39node14 : ¬Holds A [0,1,3,7,9,10,30,37,38] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (add_child (case39node13 hf hb hp avoid) (no_children A))
    [(0,0),(3,7),(10,5),(7,4),(0,11),(9,2),(22,9),(23,8),(7,2),(30,5),(36,2),(1,3),(40,1),(42,1),(44,1),(46,1),(48,1),(3,7),(10,3),(7,4),(7,2),(9,2),(1,4),(0,2),(7,2)] (by decide)

private theorem case39node15 : ¬Holds A [0,1,3,7,9,10,37,38] := by
  exact hinted_branch hf hb (hp 20 (by decide)) (add_child (case39node14 hf hb hp avoid) (no_children A))
    [(0,11),(1,10),(0,10),(3,8),(10,15),(3,7),(26,7),(7,4),(36,2),(9,2),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(0,10),(10,7),(0,8),(0,13),(3,7),(7,2),(0,4),(1,4),(0,2),(0,0)] (by decide)

private theorem case39node16 : ¬Holds A [0,1,3,7,10,37,38] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case39node12 hf hb hp avoid) (add_child (case39node15 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0),(0,4),(1,3),(1,4),(7,4),(0,2),(7,16),(10,15),(0,4),(0,4),(0,2),(1,4)] (by decide)

private theorem case39node17 : ¬Holds A [0,1,3,7,8,12,37,38] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (no_children A)
    [(8,3),(7,2),(0,8),(8,5),(6,2),(1,3),(1,4),(7,6),(0,2),(19,10),(3,18),(7,2),(6,2),(1,4),(0,2),(1,3)] (by decide)

private theorem case39node18 : ¬Holds A [0,1,3,8,12,37,38] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case39node17 hf hb hp avoid) (no_children A))
    [(1,3),(6,2),(7,2),(0,2),(3,6),(8,3),(4,3),(0,0)] (by decide)

private theorem case39node19 : ¬Holds A [0,1,3,37,38] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case39node11 hf hb hp avoid) (add_child (case39node16 hf hb hp avoid) (add_child (case39node18 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case39node20 : ¬Holds A [0,1,4,6,9,16,37,38] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (no_children A)
    [(1,4),(4,3),(4,2),(10,4),(0,4),(0,2),(13,4),(4,6),(4,2),(3,2),(4,7)] (by decide)

private theorem case39node21 : ¬Holds A [0,1,4,6,9,37,38] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (add_child (case39node20 hf hb hp avoid) (no_children A))
    [(0,0),(1,9),(4,6),(4,10),(6,4),(1,6),(6,17),(23,8),(4,3),(1,4),(36,2),(4,2),(40,1),(42,1),(44,1),(46,1),(48,1),(4,6),(6,4),(1,10),(4,3),(1,6),(6,17),(0,2),(4,3)] (by decide)

private theorem case39node22 : ¬Holds A [0,1,4,6,37,38] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case39node21 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case39node23 : ¬Holds A [0,1,37,38] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case39node19 hf hb hp avoid) (add_child (case39node11 hf hb hp avoid) (add_child (case39node22 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case39node24 : ¬Holds A [0,1,38] := by
  exact hinted_branch hf hb (hp 37 (by decide)) (add_child (case39node8 hf hb hp avoid) (add_child (case39node23 hf hb hp avoid) (no_children A)))
    [(1,0),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(0,0),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1)] (by decide)

private theorem case39node25 : ¬Holds A [0,2,3,5,9,11,12,27,35,36,38] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(11,2),(0,10),(19,5),(9,2),(3,10),(2,4),(3,3),(0,4),(12,14),(2,2),(39,1),(41,1),(43,1),(45,1),(11,2),(11,2),(0,10),(3,3),(9,2),(3,10),(0,2)] (by decide)

private theorem case39node26 : ¬Holds A [0,2,3,5,9,11,27,35,36,38] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case39node25 hf hb hp avoid) (no_children A))
    [(9,2),(0,0),(2,4),(3,3),(0,4),(3,7),(2,2),(5,7),(0,10),(0,2),(2,10),(2,4),(0,4),(2,2),(0,4),(3,7)] (by decide)

private theorem case39node27 : ¬Holds A [0,2,3,5,9,11,14,27,35,36,38] := by
  exact hinted_branch hf hb (hp 17 (by decide)) (no_children A)
    [(11,4),(14,3),(11,5),(2,10),(9,3),(2,11),(23,7),(9,2),(3,12),(2,4),(35,2),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(14,2),(13,2),(2,10),(9,3),(3,3),(5,10),(9,2),(0,2)] (by decide)

private theorem case39node28 : ¬Holds A [0,2,3,5,9,27,35,36,38] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case39node26 hf hb hp avoid) (add_child (case39node27 hf hb hp avoid) (no_children A)))
    [(2,4),(3,3),(0,4),(1,0),(2,2),(5,5),(5,16),(0,2),(2,8),(5,2),(2,2),(0,0),(2,2)] (by decide)

private theorem case39node29 : ¬Holds A [0,2,3,5,9,35,36,38] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (add_child (case39node28 hf hb hp avoid) (no_children A))
    [(0,10),(5,16),(2,8),(3,7),(2,13),(5,5),(24,7),(32,4),(34,2),(0,0),(2,4),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(2,8),(2,8),(9,4),(0,6),(2,4),(0,4),(2,2),(0,6),(0,0)] (by decide)

private theorem case39node30 : ¬Holds A [0,2,3,5,9,12,35,36,38] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(5,5),(0,10),(5,8),(0,6),(3,10),(2,4),(3,3),(0,4),(12,14),(2,2),(39,1),(41,1),(43,1),(45,1),(12,2),(11,2),(0,10),(3,3),(0,6),(3,10),(0,2)] (by decide)

private theorem case39node31 : ¬Holds A [0,2,3,5,35,36,38] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case39node29 hf hb hp avoid) (add_child (case39node30 hf hb hp avoid) (no_children A)))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(0,19),(2,2),(2,2),(0,0)] (by decide)

private theorem case39node32 : ¬Holds A [0,2,3,5,9,25,35,37,38] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (no_children A)
    [(0,6),(12,14),(2,4),(3,3),(0,4),(15,6),(2,2),(9,9),(0,10),(0,2),(20,6),(2,4),(0,4),(2,2),(0,4),(3,7)] (by decide)

private theorem case39node33 : ¬Holds A [0,2,3,5,9,37,38] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case39node32 hf hb hp avoid) (no_children A))
    [(3,7),(2,8),(5,5),(0,10),(3,9),(0,6),(5,17),(2,4),(3,3),(0,4),(0,0),(2,2),(39,1),(41,1),(43,1),(45,1),(5,5),(9,3),(0,10),(3,3),(0,6),(5,17),(0,2)] (by decide)

private theorem case39node34 : ¬Holds A [0,2,3,5,9,12,37,38] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(5,5),(0,10),(5,8),(0,6),(3,10),(2,4),(3,3),(0,4),(12,14),(2,2),(39,1),(41,1),(43,1),(45,1),(12,2),(11,2),(0,10),(3,3),(0,6),(3,10),(0,2)] (by decide)

private theorem case39node35 : ¬Holds A [0,2,3,5,12,18,37,38] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(12,4),(16,2),(17,2),(3,10),(5,8),(0,6),(0,10),(2,4),(3,3),(0,4),(12,14),(2,2),(39,1),(41,1),(43,1),(45,1),(12,2),(11,2),(0,10),(3,3),(0,6),(0,10),(0,2)] (by decide)

private theorem case39node36 : ¬Holds A [0,2,3,5,37,38] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case39node33 hf hb hp avoid) (add_child (case39node34 hf hb hp avoid) (add_child (case39node35 hf hb hp avoid) (no_children A))))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(2,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case39node37 : ¬Holds A [0,2,3,5,38] := by
  exact hinted_branch hf hb (hp 37 (by decide)) (add_child (case39node31 hf hb hp avoid) (add_child (case39node36 hf hb hp avoid) (no_children A)))
    [(1,0),(39,1),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(0,0),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1)] (by decide)

private theorem case39node38 : ¬Holds A [0,2,3,8,12,38] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(8,5),(12,4),(2,7),(3,6),(0,13),(3,10),(8,3),(8,16),(0,13),(2,6),(0,4),(2,4),(40,1),(42,1),(44,1),(46,1),(48,1),(2,7),(2,7),(8,3),(2,19),(0,4),(2,2),(8,16),(0,13)] (by decide)

private theorem case39node39 : ¬Holds A [0,2,3,38] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case39node37 hf hb hp avoid) (add_child (case39node38 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case39node40 : ¬Holds A [0,38] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case39node24 hf hb hp avoid) (add_child (case39node39 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case39node41 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 38 (by decide)) (add_child (case39node40 hf hb hp avoid) (no_children A))
    [(0,0),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(39,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1)] (by decide)

private theorem case39node42 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case39node41 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified39 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 39))
    (hp : ∀ x<39, Protected A x) : ∃ s∈boundaryCatalog 39, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case39node42 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 40)) (hp : ∀ x<40, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 40, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case40node0 : ¬Holds A [0,1,27,31,36,37,39] := by
  exact hinted_branch hf hb (hp 23 (by decide)) (no_children A)
    [(23,5),(25,7),(25,7),(27,3),(1,19),(33,4),(35,2),(1,16),(15,13),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(21,4),(19,7),(26,6),(15,13),(18,10),(27,3),(1,16),(15,13),(27,6),(33,4),(31,4)] (by decide)

private theorem case40node1 : ¬Holds A [0,1,4,16,22,34,36,37,39] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (no_children A)
    [(5,18),(1,4),(1,4),(0,2),(4,10),(4,7),(0,4),(1,4)] (by decide)

private theorem case40node2 : ¬Holds A [0,1,16,22,34,36,37,39] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case40node1 hf hb hp avoid) (no_children A))
    [(0,0),(1,3),(0,2),(10,7),(8,5),(0,2),(0,2)] (by decide)

private theorem case40node3 : ¬Holds A [0,1,24,28,34,36,37,39] := by
  exact hinted_branch hf hb (hp 33 (by decide)) (no_children A)
    [(33,4),(34,2),(34,2),(24,7),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(32,3),(34,2),(24,4),(24,6),(36,2),(21,4),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1)] (by decide)

private theorem case40node4 : ¬Holds A [0,1,3,7,9,10,12,16,27,28,30,34,36,37,39] := by
  exact hinted_branch hf hb (hp 26 (by decide)) (no_children A)
    [(26,2),(7,10),(24,4),(27,2),(10,7),(28,4),(36,2),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(24,4),(24,4),(27,2),(10,7),(28,4),(10,3),(27,4),(0,10),(7,2),(0,4),(1,4),(0,2),(7,4)] (by decide)

private theorem case40node5 : ¬Holds A [0,1,3,7,9,10,12,27,28,30,34,36,37,39] := by
  exact hinted_branch hf hb (hp 22 (by decide)) (add_child (case40node4 hf hb hp avoid) (no_children A))
    [(22,7),(21,4),(26,2),(1,10),(26,2),(28,3),(0,0),(27,2),(36,2),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(20,8),(24,4),(1,10),(26,2),(7,6),(0,0),(7,2),(10,3),(1,4),(0,2),(9,2)] (by decide)

private theorem case40node6 : ¬Holds A [0,1,3,7,9,12,27,28,30,34,36,37,39] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case40node5 hf hb hp avoid) (no_children A))
    [(1,4),(5,2),(0,2),(0,0),(7,2),(0,2),(0,2)] (by decide)

private theorem case40node7 : ¬Holds A [0,1,3,9,12,13,27,28,30,34,36,37,39] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(12,2),(9,4),(0,10),(11,2),(22,7),(24,4),(26,2),(1,7),(0,4),(1,3),(24,4),(1,13),(0,2),(40,1),(42,1),(9,4),(10,4),(11,2),(0,4),(19,10),(0,2),(1,7)] (by decide)

private theorem case40node8 : ¬Holds A [0,1,3,9,12,27,28,30,34,36,37,39] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case40node6 hf hb hp avoid) (add_child (case40node7 hf hb hp avoid) (no_children A)))
    [(1,3),(0,4),(0,0),(0,2),(1,0),(9,4),(0,4),(0,0)] (by decide)

private theorem case40node9 : ¬Holds A [0,1,3,9,27,28,30,34,36,37,39] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (add_child (case40node8 hf hb hp avoid) (no_children A))
    [(0,0),(9,3),(1,14),(3,7),(20,8),(17,6),(0,4),(26,2),(20,8),(21,10),(0,2),(23,8),(24,4),(9,2),(8,2),(0,4),(0,5),(0,2),(0,4)] (by decide)

private theorem case40node10 : ¬Holds A [0,1,3,27,28,30,34,36,37,39] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (add_child (case40node9 hf hb hp avoid) (no_children A))
    [(18,10),(20,8),(16,7),(21,4),(26,2),(23,8),(24,4),(28,3),(26,2),(0,0),(36,2),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(19,10),(20,8),(15,7),(22,7),(3,6),(0,4),(11,15),(0,2),(0,0)] (by decide)

private theorem case40node11 : ¬Holds A [0,1,28,30,34,36,37,39] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case40node10 hf hb hp avoid) (no_children A))
    [(0,16),(17,12),(19,10),(12,10),(23,8),(20,6),(21,10),(28,2),(28,4),(30,4),(34,2),(26,3),(0,0),(41,1),(43,1),(45,1),(0,15),(17,12),(0,10),(19,10),(0,6),(21,10),(22,7)] (by decide)

private theorem case40node12 : ¬Holds A [0,1,28,34,36,37,39] := by
  exact hinted_branch hf hb (hp 32 (by decide)) (add_child (case40node3 hf hb hp avoid) (add_child (case40node11 hf hb hp avoid) (no_children A)))
    [(32,3),(28,4),(1,0),(34,2),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(28,4),(1,0),(34,2),(0,0),(22,7),(36,2),(0,19),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1)] (by decide)

private theorem case40node13 : ¬Holds A [0,1,34,36,37,39] := by
  exact hinted_branch hf hb (hp 28 (by decide)) (add_child (case40node2 hf hb hp avoid) (add_child (case40node12 hf hb hp avoid) (no_children A)))
    [(1,0),(29,6),(30,3),(31,4),(32,3),(36,2),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(29,6),(26,5),(31,4),(32,3),(33,4),(0,0),(34,2),(1,20),(1,10),(36,2),(0,18),(40,1),(41,1),(42,1)] (by decide)

private theorem case40node14 : ¬Holds A [0,1,36,37,39] := by
  exact hinted_branch hf hb (hp 35 (by decide)) (add_child (case40node0 hf hb hp avoid) (add_child (case40node13 hf hb hp avoid) (no_children A)))
    [(35,2),(1,0),(33,4),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(33,4),(33,4),(36,2),(0,0),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1)] (by decide)

private theorem case40node15 : ¬Holds A [0,1,3,4,9,13,38,39] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(4,6),(3,7),(0,10),(9,3),(0,10),(9,16),(0,5),(1,4),(0,4),(3,2),(9,16),(1,13),(0,2),(40,1),(42,1),(9,4),(10,4),(9,3),(0,4),(0,20),(0,2),(1,4)] (by decide)

private theorem case40node16 : ¬Holds A [0,1,3,4,10,15,38,39] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case40node17 : ¬Holds A [0,1,3,4,38,39] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case40node15 hf hb hp avoid) (add_child (case40node16 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case40node18 : ¬Holds A [0,1,3,7,10,12,30,38,39] := by
  exact hinted_branch hf hb (hp 17 (by decide)) (no_children A)
    [(7,6),(1,10),(1,10),(10,3),(7,4),(22,9),(10,2),(24,8),(12,14),(8,3),(37,2),(0,4),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(12,4),(7,4),(10,2),(7,4),(22,9),(10,2),(0,13),(12,14)] (by decide)

private theorem case40node19 : ¬Holds A [0,1,3,7,10,12,38,39] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (add_child (case40node18 hf hb hp avoid) (no_children A))
    [(3,10),(0,11),(1,10),(12,7),(7,6),(1,16),(27,7),(10,3),(37,2),(0,0),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(1,10),(7,6),(12,4),(7,4),(10,2),(9,4),(10,3),(1,3),(0,0),(10,2)] (by decide)

private theorem case40node20 : ¬Holds A [0,1,3,7,10,38,39] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (add_child (case40node19 hf hb hp avoid) (no_children A))
    [(0,0),(7,4),(0,8),(3,7),(0,9),(3,8),(0,4),(1,3),(1,4),(21,10),(0,2),(7,17),(10,15),(7,4),(0,8),(0,4),(1,4),(0,2),(0,4)] (by decide)

private theorem case40node21 : ¬Holds A [0,1,3,7,8,12,38,39] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (no_children A)
    [(8,3),(7,2),(0,8),(8,5),(6,2),(1,3),(1,4),(7,6),(0,2),(0,20),(1,20),(7,2),(6,2),(1,4),(0,2),(1,3)] (by decide)

private theorem case40node22 : ¬Holds A [0,1,3,8,12,38,39] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case40node21 hf hb hp avoid) (no_children A))
    [(1,3),(6,2),(7,2),(0,2),(3,6),(8,3),(4,3),(0,0)] (by decide)

private theorem case40node23 : ¬Holds A [0,1,3,38,39] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case40node17 hf hb hp avoid) (add_child (case40node20 hf hb hp avoid) (add_child (case40node22 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case40node24 : ¬Holds A [0,1,4,6,9,38,39] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (no_children A)
    [(4,18),(6,17),(0,20),(0,10),(1,9),(6,11),(27,7),(4,6),(37,2),(6,4),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(6,17),(1,9),(0,10),(9,5),(1,6),(15,13),(1,4),(4,2),(0,4),(1,6)] (by decide)

private theorem case40node25 : ¬Holds A [0,1,4,6,38,39] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case40node24 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case40node26 : ¬Holds A [0,1,38,39] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case40node23 hf hb hp avoid) (add_child (case40node17 hf hb hp avoid) (add_child (case40node25 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case40node27 : ¬Holds A [0,1,39] := by
  exact hinted_branch hf hb (hp 38 (by decide)) (add_child (case40node14 hf hb hp avoid) (add_child (case40node26 hf hb hp avoid) (no_children A)))
    [(1,0),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(0,0),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1)] (by decide)

private theorem case40node28 : ¬Holds A [0,2,3,5,9,27,36,37,39] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(2,8),(3,7),(0,10),(5,5),(0,13),(5,17),(0,6),(23,8),(2,4),(3,3),(0,4),(36,2),(40,1),(42,1),(44,1),(46,1),(48,1),(3,7),(0,10),(5,5),(2,4),(0,4),(2,2),(9,15),(2,4)] (by decide)

private theorem case40node29 : ¬Holds A [0,2,3,5,36,37,39] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (add_child (case40node28 hf hb hp avoid) (no_children A))
    [(0,19),(2,18),(3,18),(5,17),(2,13),(3,11),(24,7),(25,8),(0,6),(0,0),(36,2),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(2,18),(3,18),(3,10),(0,6),(2,4),(0,4),(2,2),(0,6),(0,0)] (by decide)

private theorem case40node30 : ¬Holds A [0,2,3,5,9,11,12,14,27,30,36,38,39] := by
  exact hinted_branch hf hb (hp 17 (by decide)) (no_children A)
    [(11,4),(12,3),(9,4),(2,10),(11,2),(14,9),(5,10),(9,2),(27,4),(2,4),(36,2),(0,4),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(14,2),(11,2),(2,10),(11,2),(3,3),(5,10),(9,2),(0,2)] (by decide)

private theorem case40node31 : ¬Holds A [0,2,3,5,9,11,12,26,27,30,36,38,39] := by
  exact hinted_branch hf hb (hp 22 (by decide)) (no_children A)
    [(22,5),(21,4),(24,4),(25,2),(0,10),(5,7),(26,2),(9,4),(2,13),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(20,4),(24,4),(25,2),(0,10),(5,7),(9,2),(2,4),(0,4),(2,2),(26,7),(27,4)] (by decide)

private theorem case40node32 : ¬Holds A [0,2,3,5,9,11,12,27,30,36,38,39] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (add_child (case40node30 hf hb hp avoid) (add_child (case40node31 hf hb hp avoid) (no_children A)))
    [(11,2),(9,4),(9,4),(9,2),(5,7),(2,4),(3,3),(0,4),(3,10),(2,2),(27,4),(24,4),(0,2),(1,0),(0,0),(9,4),(9,2),(5,7),(2,4),(0,2)] (by decide)

private theorem case40node33 : ¬Holds A [0,2,3,5,9,11,12,27,30,38,39] := by
  exact hinted_branch hf hb (hp 24 (by decide)) (add_child (case40node32 hf hb hp avoid) (no_children A))
    [(24,4),(25,2),(26,2),(3,10),(28,3),(30,5),(0,10),(5,7),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(23,3),(22,5),(0,10),(12,5),(9,6),(0,10),(9,2),(2,4),(0,4),(2,2),(11,2),(0,0)] (by decide)

private theorem case40node34 : ¬Holds A [0,2,3,5,9,11,12,27,38,39] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (add_child (case40node33 hf hb hp avoid) (no_children A))
    [(3,10),(2,10),(23,3),(12,7),(25,3),(2,8),(9,4),(0,15),(11,2),(0,0),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(5,8),(19,5),(9,4),(11,2),(2,8),(9,4),(3,3),(11,2),(0,0),(0,2)] (by decide)

private theorem case40node35 : ¬Holds A [0,2,3,5,9,11,12,38,39] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case40node34 hf hb hp avoid) (no_children A))
    [(9,4),(12,3),(11,2),(0,10),(5,8),(9,2),(3,10),(2,4),(3,3),(0,4),(12,14),(2,2),(0,0),(41,1),(43,1),(45,1),(11,2),(11,2),(0,10),(3,3),(9,2),(3,10),(0,2)] (by decide)

private theorem case40node36 : ¬Holds A [0,2,3,5,9,11,38,39] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case40node35 hf hb hp avoid) (no_children A))
    [(9,2),(0,0),(2,4),(3,3),(0,4),(3,7),(2,2),(5,7),(0,10),(0,2),(2,10),(2,4),(0,4),(2,2),(0,4),(3,7)] (by decide)

private theorem case40node37 : ¬Holds A [0,2,3,5,11,15,38,39] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,3),(2,2),(9,4),(0,6),(0,2),(12,4),(2,2),(2,2),(3,7)] (by decide)

private theorem case40node38 : ¬Holds A [0,2,3,5,11,38,39] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case40node36 hf hb hp avoid) (add_child (case40node37 hf hb hp avoid) (no_children A)))
    [(3,3),(0,4),(0,0),(2,2),(1,0),(5,7),(0,2),(3,19),(0,4),(0,0),(0,2)] (by decide)

private theorem case40node39 : ¬Holds A [0,2,3,5,16,17,23,24,38,39] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,3),(2,2),(2,8),(0,6),(0,2),(16,2),(2,2),(2,2),(2,8)] (by decide)

private theorem case40node40 : ¬Holds A [0,2,3,5,17,23,38,39] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case40node39 hf hb hp avoid) (no_children A))
    [(2,4),(3,3),(0,4),(11,4),(2,2),(13,6),(14,4),(0,2),(0,0),(5,2),(2,2),(5,7),(2,2)] (by decide)

private theorem case40node41 : ¬Holds A [0,2,3,5,38,39] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (add_child (case40node38 hf hb hp avoid) (add_child (case40node40 hf hb hp avoid) (no_children A)))
    [(0,0),(0,6),(5,5),(2,4),(3,3),(0,4),(1,0),(2,2),(0,20),(20,10),(0,2),(5,18),(0,6),(3,3),(2,4),(3,3),(0,2)] (by decide)

private theorem case40node42 : ¬Holds A [0,2,3,5,39] := by
  exact hinted_branch hf hb (hp 38 (by decide)) (add_child (case40node29 hf hb hp avoid) (add_child (case40node41 hf hb hp avoid) (no_children A)))
    [(1,0),(40,1),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(0,0),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1)] (by decide)

private theorem case40node43 : ¬Holds A [0,2,3,8,11,12,17,30,39] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(8,5),(12,4),(8,4),(11,2),(2,10),(3,10),(10,2),(11,7),(0,13),(3,5),(0,4),(2,4),(40,1),(42,1),(44,1),(46,1),(48,1),(8,4),(8,4),(10,2),(2,10),(0,4),(2,2),(11,7),(0,13)] (by decide)

private theorem case40node44 : ¬Holds A [0,2,3,8,11,12,30,39] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case40node43 hf hb hp avoid) (no_children A))
    [(3,5),(0,4),(2,4),(2,2),(0,16),(0,0),(0,2),(8,4),(0,4),(2,4),(0,2)] (by decide)

private theorem case40node45 : ¬Holds A [0,2,3,8,11,12,39] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (add_child (case40node44 hf hb hp avoid) (no_children A))
    [(3,10),(2,10),(3,9),(12,7),(11,15),(8,5),(27,7),(8,4),(11,2),(0,0),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(3,9),(11,7),(12,4),(11,2),(8,5),(9,4),(8,4),(11,2),(0,0),(0,2)] (by decide)

private theorem case40node46 : ¬Holds A [0,2,3,8,12,39] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case40node45 hf hb hp avoid) (no_children A))
    [(2,4),(2,2),(7,2),(0,0),(0,2),(8,3),(2,2),(0,2)] (by decide)

private theorem case40node47 : ¬Holds A [0,2,3,39] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case40node42 hf hb hp avoid) (add_child (case40node46 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case40node48 : ¬Holds A [0,39] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case40node27 hf hb hp avoid) (add_child (case40node47 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case40node49 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 39 (by decide)) (add_child (case40node48 hf hb hp avoid) (no_children A))
    [(0,0),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(40,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1)] (by decide)

private theorem case40node50 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case40node49 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified40 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 40))
    (hp : ∀ x<40, Protected A x) : ∃ s∈boundaryCatalog 40, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case40node50 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 41)) (hp : ∀ x<41, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 41, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case41node0 : ¬Holds A [0,1,13,28,29,31,32,37,38,40] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (no_children A)
    [(27,2),(26,4),(25,4),(28,2),(29,4),(13,10),(31,2),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(25,4),(25,4),(28,2),(19,10),(13,10),(31,2),(28,4),(29,4),(36,2),(1,7),(16,13),(37,2),(0,15)] (by decide)

private theorem case41node1 : ¬Holds A [0,1,28,29,31,32,37,38,40] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (add_child (case41node0 hf hb hp avoid) (no_children A))
    [(0,0),(0,15),(1,15),(1,10),(1,9),(18,6),(25,4),(27,2),(21,9),(22,10),(31,2),(0,2),(25,4),(37,2),(0,15),(1,15),(16,13),(1,5),(8,11),(19,10)] (by decide)

private theorem case41node2 : ¬Holds A [0,1,28,32,37,38,40] := by
  exact hinted_branch hf hb (hp 30 (by decide)) (add_child (case41node1 hf hb hp avoid) (no_children A))
    [(28,3),(0,0),(34,4),(36,2),(34,4),(32,4),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(0,0),(26,7),(24,5),(34,4),(32,4),(36,2),(16,13),(0,15),(37,2),(0,11),(41,1),(42,1),(43,1),(44,1),(45,1)] (by decide)

private theorem case41node3 : ¬Holds A [0,1,3,4,13,31,35,37,38,40] := by
  exact hinted_branch hf hb (hp 17 (by decide)) (no_children A)
    [(3,15),(13,4),(3,17),(3,11),(25,7),(27,5),(23,7),(24,8),(31,3),(0,5),(1,4),(37,2),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(1,16),(3,17),(3,18),(4,18),(1,4),(3,2),(24,8),(25,7)] (by decide)

private theorem case41node4 : ¬Holds A [0,1,3,4,35,37,38,40] := by
  exact hinted_branch hf hb (hp 22 (by decide)) (add_child (case41node3 hf hb hp avoid) (no_children A))
    [(4,19),(4,18),(3,18),(19,10),(30,6),(32,4),(34,4),(35,2),(30,6),(0,0),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(3,18),(1,18),(3,17),(14,13),(17,11),(4,7),(0,5),(0,4),(0,0),(0,2),(33,3)] (by decide)

private theorem case41node5 : ¬Holds A [0,1,3,7,10,35,37,38,40] := by
  exact hinted_branch hf hb (hp 20 (by decide)) (no_children A)
    [(0,11),(1,10),(10,15),(3,8),(16,13),(25,6),(32,4),(7,4),(35,2),(3,5),(30,6),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(1,10),(10,7),(0,8),(0,13),(15,11),(0,8),(0,4),(1,4),(0,2),(30,6)] (by decide)

private theorem case41node6 : ¬Holds A [0,1,3,8,12,35,37,38,40] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(3,6),(1,8),(1,8),(8,3),(1,9),(1,12),(12,14),(0,4),(1,3),(0,5),(33,3),(0,2),(12,14),(37,2),(8,4),(9,4),(8,3),(1,3),(1,18),(3,17)] (by decide)

private theorem case41node7 : ¬Holds A [0,1,3,35,37,38,40] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case41node4 hf hb hp avoid) (add_child (case41node5 hf hb hp avoid) (add_child (case41node6 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case41node8 : ¬Holds A [0,1,4,6,9,35,37,38,40] := by
  exact hinted_branch hf hb (hp 23 (by decide)) (no_children A)
    [(9,15),(9,14),(4,18),(20,10),(27,5),(33,3),(1,9),(30,6),(37,2),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(9,14),(4,18),(1,9),(19,9),(0,10),(1,6),(30,6),(1,4),(4,2),(33,3),(6,4)] (by decide)

private theorem case41node9 : ¬Holds A [0,1,4,6,35,37,38,40] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case41node8 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case41node10 : ¬Holds A [0,1,35,37,38,40] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case41node7 hf hb hp avoid) (add_child (case41node4 hf hb hp avoid) (add_child (case41node9 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case41node11 : ¬Holds A [0,1,37,38,40] := by
  exact hinted_branch hf hb (hp 36 (by decide)) (add_child (case41node2 hf hb hp avoid) (add_child (case41node10 hf hb hp avoid) (no_children A)))
    [(36,2),(1,0),(34,4),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(34,4),(34,4),(37,2),(0,0),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1)] (by decide)

private theorem case41node12 : ¬Holds A [0,1,3,4,9,13,39,40] := by
  exact hinted_branch hf hb (hp 17 (by decide)) (no_children A)
    [(9,5),(13,4),(3,7),(4,6),(1,13),(4,10),(9,3),(9,16),(1,13),(0,5),(1,4),(0,4),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(3,7),(3,7),(9,3),(3,19),(1,4),(3,2),(9,16),(1,13)] (by decide)

private theorem case41node13 : ¬Holds A [0,1,3,4,10,15,39,40] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case41node14 : ¬Holds A [0,1,3,4,39,40] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case41node12 hf hb hp avoid) (add_child (case41node13 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case41node15 : ¬Holds A [0,1,3,7,10,22,39,40] := by
  exact hinted_branch hf hb (hp 23 (by decide)) (no_children A)
    [(7,17),(10,16),(10,16),(0,11),(1,10),(3,16),(3,8),(10,7),(22,10),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(3,19),(19,4),(3,8),(1,10),(7,4),(3,5),(10,7),(22,10),(1,3),(7,4),(10,13)] (by decide)

private theorem case41node16 : ¬Holds A [0,1,3,7,10,39,40] := by
  exact hinted_branch hf hb (hp 22 (by decide)) (add_child (case41node15 hf hb hp avoid) (no_children A))
    [(0,0),(7,17),(0,11),(1,10),(10,9),(3,8),(28,7),(1,15),(38,2),(7,4),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(0,11),(0,11),(1,10),(10,5),(7,6),(16,13),(1,8),(0,4),(1,4),(0,2),(3,5)] (by decide)

private theorem case41node17 : ¬Holds A [0,1,3,7,8,12,18,39,40] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (no_children A)
    [(8,3),(7,2),(0,8),(8,5),(6,2),(1,3),(1,4),(7,6),(0,2),(8,11),(20,11),(7,2),(6,2),(1,4),(0,2),(1,3)] (by decide)

private theorem case41node18 : ¬Holds A [0,1,3,7,8,12,39,40] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case41node17 hf hb hp avoid) (no_children A))
    [(6,2),(1,3),(8,3),(7,2),(0,2),(3,5),(0,0),(3,2),(0,2),(7,2)] (by decide)

private theorem case41node19 : ¬Holds A [0,1,3,8,12,39,40] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case41node18 hf hb hp avoid) (no_children A))
    [(1,3),(6,2),(7,2),(0,2),(3,6),(8,3),(4,3),(0,0)] (by decide)

private theorem case41node20 : ¬Holds A [0,1,3,39,40] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case41node14 hf hb hp avoid) (add_child (case41node16 hf hb hp avoid) (add_child (case41node19 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case41node21 : ¬Holds A [0,1,4,6,9,10,15,39,40] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(6,5),(10,4),(6,4),(9,2),(0,10),(1,10),(8,2),(1,4),(0,16),(4,2),(6,10),(0,4),(0,2),(15,13),(42,1),(6,4),(6,4),(8,2),(0,10),(1,10),(0,2),(1,4)] (by decide)

private theorem case41node22 : ¬Holds A [0,1,4,6,9,10,39,40] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (add_child (case41node21 hf hb hp avoid) (no_children A))
    [(6,4),(9,2),(6,5),(0,10),(8,2),(1,4),(0,10),(4,2),(0,11),(0,4),(0,2),(6,18),(9,16),(9,2),(8,2),(0,0),(8,2),(0,2),(0,10)] (by decide)

private theorem case41node23 : ¬Holds A [0,1,4,6,9,39,40] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case41node22 hf hb hp avoid) (no_children A))
    [(4,3),(1,4),(6,4),(4,2),(6,4),(0,4),(0,2),(4,19),(9,16),(1,4),(0,0),(0,2),(6,4)] (by decide)

private theorem case41node24 : ¬Holds A [0,1,4,6,39,40] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case41node23 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case41node25 : ¬Holds A [0,1,39,40] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case41node20 hf hb hp avoid) (add_child (case41node14 hf hb hp avoid) (add_child (case41node24 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case41node26 : ¬Holds A [0,1,40] := by
  exact hinted_branch hf hb (hp 39 (by decide)) (add_child (case41node11 hf hb hp avoid) (add_child (case41node25 hf hb hp avoid) (no_children A)))
    [(1,0),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(0,0),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1)] (by decide)

private theorem case41node27 : ¬Holds A [0,2,3,5,28,32,37,38,40] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(2,14),(16,13),(19,10),(3,10),(3,9),(0,6),(27,6),(2,4),(3,3),(0,4),(32,4),(2,2),(37,2),(41,1),(43,1),(45,1),(16,13),(5,7),(0,10),(3,3),(0,6),(5,17),(0,2)] (by decide)

private theorem case41node28 : ¬Holds A [0,2,3,5,11,35,37,38,40] := by
  exact hinted_branch hf hb (hp 23 (by decide)) (no_children A)
    [(11,13),(0,12),(5,17),(2,10),(27,5),(33,3),(5,7),(30,6),(37,2),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(0,12),(3,9),(5,7),(11,5),(18,11),(5,7),(30,6),(3,3),(32,4),(33,3),(0,2)] (by decide)

private theorem case41node29 : ¬Holds A [0,2,3,5,17,23,35,37,38,40] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(5,10),(15,2),(16,2),(17,4),(0,6),(9,15),(2,4),(3,3),(0,4),(32,4),(2,2),(35,2),(17,10),(0,2),(42,1),(13,3),(0,6),(2,4),(0,4),(2,2),(2,4),(3,3)] (by decide)

private theorem case41node30 : ¬Holds A [0,2,3,5,35,37,38,40] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (add_child (case41node28 hf hb hp avoid) (add_child (case41node29 hf hb hp avoid) (no_children A)))
    [(0,0),(0,6),(5,5),(2,4),(3,3),(0,4),(1,0),(2,2),(19,9),(20,10),(0,2),(33,3),(0,6),(3,3),(2,4),(3,3),(0,2)] (by decide)

private theorem case41node31 : ¬Holds A [0,2,3,5,37,38,40] := by
  exact hinted_branch hf hb (hp 36 (by decide)) (add_child (case41node27 hf hb hp avoid) (add_child (case41node30 hf hb hp avoid) (no_children A)))
    [(36,2),(1,0),(34,4),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(34,4),(34,4),(37,2),(0,0),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1)] (by decide)

private theorem case41node32 : ¬Holds A [0,2,3,5,9,11,12,27,39,40] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(11,2),(9,4),(9,4),(9,2),(5,7),(2,4),(3,3),(0,4),(3,10),(2,2),(27,7),(0,13),(0,2),(12,15),(14,14),(9,4),(9,2),(5,7),(2,4),(0,2)] (by decide)

private theorem case41node33 : ¬Holds A [0,2,3,5,9,11,12,39,40] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case41node32 hf hb hp avoid) (no_children A))
    [(9,4),(12,3),(11,2),(0,10),(5,8),(9,2),(3,10),(2,4),(3,3),(0,4),(11,15),(2,2),(0,0),(41,1),(43,1),(45,1),(11,2),(11,2),(0,10),(3,3),(9,2),(3,10),(0,2)] (by decide)

private theorem case41node34 : ¬Holds A [0,2,3,5,9,39,40] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case41node33 hf hb hp avoid) (no_children A))
    [(0,6),(0,0),(2,4),(3,3),(0,4),(3,7),(2,2),(9,16),(0,10),(0,2),(20,11),(2,4),(0,4),(2,2),(0,4),(3,7)] (by decide)

private theorem case41node35 : ¬Holds A [0,2,3,5,9,12,39,40] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case41node33 hf hb hp avoid) (no_children A))
    [(0,6),(0,0),(2,4),(3,3),(0,4),(9,4),(2,2),(0,13),(0,10),(0,2),(20,11),(2,4),(0,4),(2,2),(0,4),(9,4)] (by decide)

private theorem case41node36 : ¬Holds A [0,2,3,5,12,18,39,40] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (no_children A)
    [(0,6),(0,10),(2,4),(3,3),(0,4),(12,4),(2,2),(12,7),(12,15),(0,2),(20,11),(2,4),(0,4),(2,2),(0,4),(12,4)] (by decide)

private theorem case41node37 : ¬Holds A [0,2,3,5,39,40] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case41node34 hf hb hp avoid) (add_child (case41node35 hf hb hp avoid) (add_child (case41node36 hf hb hp avoid) (no_children A))))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(2,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case41node38 : ¬Holds A [0,2,3,5,40] := by
  exact hinted_branch hf hb (hp 39 (by decide)) (add_child (case41node31 hf hb hp avoid) (add_child (case41node37 hf hb hp avoid) (no_children A)))
    [(1,0),(41,1),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(0,0),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1)] (by decide)

private theorem case41node39 : ¬Holds A [0,2,3,8,9,11,12,17,40] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(11,2),(8,4),(9,4),(8,2),(3,10),(11,7),(7,2),(0,4),(2,4),(2,2),(11,7),(0,13),(0,2),(8,10),(8,4),(9,4),(7,2),(2,4),(0,10),(0,2)] (by decide)

private theorem case41node40 : ¬Holds A [0,2,3,8,9,11,12,40] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case41node39 hf hb hp avoid) (no_children A))
    [(7,2),(0,4),(2,4),(2,2),(9,4),(0,0),(0,2),(8,4),(0,4),(2,4),(0,2)] (by decide)

private theorem case41node41 : ¬Holds A [0,2,3,8,11,12,40] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case41node40 hf hb hp avoid) (no_children A))
    [(10,2),(0,0),(8,4),(11,2),(0,4),(2,4),(2,2),(0,13),(12,15),(0,2),(2,10),(0,0),(0,4),(2,2),(0,4),(2,4)] (by decide)

private theorem case41node42 : ¬Holds A [0,2,3,8,12,40] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case41node41 hf hb hp avoid) (no_children A))
    [(2,4),(2,2),(7,2),(0,0),(0,2),(8,3),(2,2),(0,2)] (by decide)

private theorem case41node43 : ¬Holds A [0,2,3,40] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case41node38 hf hb hp avoid) (add_child (case41node42 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case41node44 : ¬Holds A [0,40] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case41node26 hf hb hp avoid) (add_child (case41node43 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case41node45 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 40 (by decide)) (add_child (case41node44 hf hb hp avoid) (no_children A))
    [(0,0),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(41,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1)] (by decide)

private theorem case41node46 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case41node45 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified41 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 41))
    (hp : ∀ x<41, Protected A x) : ∃ s∈boundaryCatalog 41, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case41node46 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 42)) (hp : ∀ x<42, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 42, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case42node0 : ¬Holds A [0,1,6,14,24,29,30,32,33,38,39,41] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (no_children A)
    [(0,2),(0,4),(4,11),(0,4)] (by decide)

private theorem case42node1 : ¬Holds A [0,1,14,29,30,32,33,38,39,41] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case42node0 hf hb hp avoid) (no_children A))
    [(1,15),(17,13),(19,11),(12,10),(14,10),(25,5),(27,4),(14,9),(29,2),(0,0),(29,4),(37,2),(27,4),(0,2),(43,1),(45,1),(0,17),(11,4),(0,10),(0,8),(0,6),(21,10),(14,9)] (by decide)

private theorem case42node2 : ¬Holds A [0,1,29,30,32,33,38,39,41] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (add_child (case42node1 hf hb hp avoid) (no_children A))
    [(0,0),(1,15),(0,17),(11,10),(22,9),(19,6),(26,4),(28,2),(22,9),(23,10),(32,2),(30,4),(0,2),(38,2),(42,1),(1,15),(0,17),(17,13),(6,13),(9,11),(0,2),(21,10)] (by decide)

private theorem case42node3 : ¬Holds A [0,1,29,33,38,39,41] := by
  exact hinted_branch hf hb (hp 31 (by decide)) (add_child (case42node2 hf hb hp avoid) (no_children A))
    [(29,3),(0,0),(35,4),(37,2),(35,4),(33,4),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(0,0),(27,7),(25,5),(35,4),(33,4),(37,2),(17,13),(1,15),(38,2),(1,11),(42,1),(43,1),(44,1),(45,1),(46,1)] (by decide)

private theorem case42node4 : ¬Holds A [0,1,14,22,36,38,39,41] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (no_children A)
    [(0,2),(3,20),(6,9),(3,20)] (by decide)

private theorem case42node5 : ¬Holds A [0,1,3,12,27,30,36,38,39,41] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(16,12),(12,4),(18,10),(22,9),(24,4),(3,10),(22,9),(1,12),(24,4),(34,3),(0,4),(1,3),(38,2),(42,1),(44,1),(46,1),(48,1),(3,13),(18,10),(1,10),(1,20),(0,4),(22,9),(0,2),(24,4)] (by decide)

private theorem case42node6 : ¬Holds A [0,1,12,30,36,38,39,41] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case42node5 hf hb hp avoid) (no_children A))
    [(0,16),(12,3),(19,12),(12,10),(1,12),(20,6),(12,10),(22,8),(31,6),(30,4),(35,4),(36,2),(0,0),(0,2),(43,1),(45,1),(12,2),(11,2),(0,10),(19,12),(0,6),(3,10),(22,9)] (by decide)

private theorem case42node7 : ¬Holds A [0,1,23,25,26,30,36,38,39,41] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (no_children A)
    [(5,19),(1,4),(7,17),(0,2),(1,13),(10,14),(0,4),(7,17)] (by decide)

private theorem case42node8 : ¬Holds A [0,1,30,36,38,39,41] := by
  exact hinted_branch hf hb (hp 24 (by decide)) (add_child (case42node6 hf hb hp avoid) (add_child (case42node7 hf hb hp avoid) (no_children A)))
    [(24,7),(1,0),(26,3),(21,10),(28,3),(34,3),(0,19),(31,6),(38,2),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(22,9),(22,5),(18,10),(20,9),(19,11),(0,19),(31,6),(0,9),(30,4),(34,3),(0,2),(0,0)] (by decide)

private theorem case42node9 : ¬Holds A [0,1,36,38,39,41] := by
  exact hinted_branch hf hb (hp 30 (by decide)) (add_child (case42node4 hf hb hp avoid) (add_child (case42node8 hf hb hp avoid) (no_children A)))
    [(1,0),(31,6),(32,3),(33,4),(34,3),(38,2),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(31,6),(28,5),(33,4),(34,3),(35,4),(0,19),(36,2),(0,0),(1,21),(38,2),(0,20),(42,1),(43,1),(44,1),(45,1)] (by decide)

private theorem case42node10 : ¬Holds A [0,1,38,39,41] := by
  exact hinted_branch hf hb (hp 37 (by decide)) (add_child (case42node3 hf hb hp avoid) (add_child (case42node9 hf hb hp avoid) (no_children A)))
    [(37,2),(1,0),(35,4),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(35,4),(35,4),(38,2),(0,0),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1)] (by decide)

private theorem case42node11 : ¬Holds A [0,1,3,4,9,13,40,41] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(3,7),(9,5),(9,5),(0,10),(9,3),(0,11),(13,15),(0,5),(1,4),(0,4),(3,2),(0,14),(39,2),(0,2),(43,1),(45,1),(4,6),(9,3),(0,10),(7,3),(3,2),(1,21),(0,5)] (by decide)

private theorem case42node12 : ¬Holds A [0,1,3,4,10,15,40,41] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case42node13 : ¬Holds A [0,1,3,4,40,41] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case42node11 hf hb hp avoid) (add_child (case42node12 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case42node14 : ¬Holds A [0,1,3,7,10,40,41] := by
  exact hinted_branch hf hb (hp 22 (by decide)) (no_children A)
    [(3,20),(7,18),(0,11),(1,10),(10,9),(3,8),(28,7),(1,15),(0,8),(7,4),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(0,11),(0,11),(1,10),(10,5),(7,6),(16,13),(1,8),(0,4),(1,4),(0,2),(3,5)] (by decide)

private theorem case42node15 : ¬Holds A [0,1,3,8,12,40,41] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(1,8),(12,3),(3,6),(3,10),(3,9),(8,3),(3,10),(3,20),(1,12),(0,4),(1,3),(0,5),(39,2),(0,2),(43,1),(45,1),(12,2),(11,2),(0,10),(3,5),(1,3),(3,10),(3,20)] (by decide)

private theorem case42node16 : ¬Holds A [0,1,3,40,41] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case42node13 hf hb hp avoid) (add_child (case42node14 hf hb hp avoid) (add_child (case42node15 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case42node17 : ¬Holds A [0,1,4,6,9,13,40,41] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (no_children A)
    [(0,10),(9,5),(6,8),(9,7),(4,6),(6,18),(6,4),(9,3),(0,14),(13,15),(4,3),(1,4),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(13,4),(4,6),(6,4),(6,5),(4,3),(6,4),(9,3),(0,2),(13,15)] (by decide)

private theorem case42node18 : ¬Holds A [0,1,4,6,9,40,41] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (add_child (case42node17 hf hb hp avoid) (no_children A))
    [(0,0),(6,4),(1,6),(4,7),(1,9),(4,3),(1,4),(0,21),(4,2),(22,10),(0,4),(0,2),(9,17),(39,2),(6,4),(1,6),(1,4),(4,2),(4,3),(1,4)] (by decide)

private theorem case42node19 : ¬Holds A [0,1,4,6,40,41] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case42node18 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case42node20 : ¬Holds A [0,1,40,41] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case42node16 hf hb hp avoid) (add_child (case42node13 hf hb hp avoid) (add_child (case42node19 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case42node21 : ¬Holds A [0,1,41] := by
  exact hinted_branch hf hb (hp 40 (by decide)) (add_child (case42node10 hf hb hp avoid) (add_child (case42node20 hf hb hp avoid) (no_children A)))
    [(1,0),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(0,0),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1)] (by decide)

private theorem case42node22 : ¬Holds A [0,2,3,5,9,11,12,14,27,29,30,32,36,38,39,41] := by
  intro hs
  exact avoid [0,2,3,5,9,11,12,14,27,29,30,32,36,38,39,41] (by decide) (maximal_trace hf hb hs (by decide))

private theorem case42node23 : ¬Holds A [0,2,3,5,9,11,12,14,27,29,30,32,38,39,41] := by
  exact hinted_branch hf hb (hp 24 (by decide)) (add_child (case42node22 hf hb hp avoid) (no_children A))
    [(24,4),(25,2),(26,2),(3,10),(27,2),(30,3),(0,10),(29,2),(38,2),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(23,3),(26,4),(0,10),(27,2),(9,6),(0,10),(9,2),(12,3),(0,4),(2,2),(11,2),(0,0)] (by decide)

private theorem case42node24 : ¬Holds A [0,2,3,5,9,11,12,14,27,29,30,38,39,41] := by
  exact hinted_branch hf hb (hp 23 (by decide)) (add_child (case42node23 hf hb hp avoid) (no_children A))
    [(5,10),(25,3),(25,3),(14,7),(29,2),(27,2),(11,4),(37,2),(29,2),(0,0),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(21,4),(25,3),(11,4),(9,4),(11,2),(11,4),(12,3),(29,2),(0,0),(11,2),(0,2)] (by decide)

private theorem case42node25 : ¬Holds A [0,2,3,5,9,11,12,14,27,29,38,39,41] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (add_child (case42node24 hf hb hp avoid) (no_children A))
    [(3,10),(2,10),(23,3),(12,7),(25,3),(12,3),(9,4),(27,2),(11,2),(0,0),(27,3),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(9,6),(11,4),(9,4),(11,2),(12,3),(9,4),(27,2),(11,2),(0,0),(0,2)] (by decide)

private theorem case42node26 : ¬Holds A [0,2,3,5,9,11,12,14,27,38,39,41] := by
  exact hinted_branch hf hb (hp 17 (by decide)) (add_child (case42node25 hf hb hp avoid) (no_children A))
    [(11,4),(12,3),(9,4),(2,10),(11,2),(2,11),(5,10),(9,2),(27,7),(2,4),(37,2),(0,4),(0,0),(43,1),(45,1),(47,1),(49,1),(51,1),(14,2),(11,2),(2,10),(11,2),(3,3),(5,10),(9,2),(0,2)] (by decide)

private theorem case42node27 : ¬Holds A [0,2,3,5,9,11,12,14,38,39,41] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case42node26 hf hb hp avoid) (no_children A))
    [(9,4),(12,3),(11,2),(0,10),(9,6),(9,2),(3,10),(2,4),(3,3),(0,4),(35,4),(2,2),(0,0),(0,15),(43,1),(45,1),(11,2),(11,2),(0,10),(3,3),(9,2),(3,10),(0,2)] (by decide)

private theorem case42node28 : ¬Holds A [0,2,3,5,9,11,12,38,39,41] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (add_child (case42node27 hf hb hp avoid) (no_children A))
    [(11,2),(9,4),(9,4),(9,2),(5,7),(2,4),(3,3),(0,4),(3,10),(2,2),(5,19),(35,4),(0,2),(11,16),(0,0),(9,4),(9,2),(5,7),(2,4),(0,2)] (by decide)

private theorem case42node29 : ¬Holds A [0,2,3,5,9,11,38,39,41] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case42node28 hf hb hp avoid) (no_children A))
    [(9,2),(0,0),(2,4),(3,3),(0,4),(3,7),(2,2),(5,7),(0,10),(0,2),(2,10),(2,4),(0,4),(2,2),(0,4),(3,7)] (by decide)

private theorem case42node30 : ¬Holds A [0,2,3,5,11,15,38,39,41] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,3),(2,2),(9,4),(0,6),(0,2),(12,4),(2,2),(2,2),(3,7)] (by decide)

private theorem case42node31 : ¬Holds A [0,2,3,5,11,38,39,41] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case42node29 hf hb hp avoid) (add_child (case42node30 hf hb hp avoid) (no_children A)))
    [(3,3),(0,4),(0,0),(2,2),(1,0),(5,7),(0,2),(3,19),(0,4),(0,0),(0,2)] (by decide)

private theorem case42node32 : ¬Holds A [0,2,3,5,38,39,41] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (add_child (case42node31 hf hb hp avoid) (no_children A))
    [(0,0),(0,6),(5,5),(2,4),(3,3),(0,4),(5,19),(2,2),(0,20),(20,10),(0,2),(5,18),(0,6),(3,3),(2,4),(3,3),(0,2)] (by decide)

private theorem case42node33 : ¬Holds A [0,2,3,5,9,11,12,14,40,41] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(11,2),(0,10),(9,6),(9,2),(3,10),(2,4),(3,3),(0,4),(3,12),(2,2),(39,2),(0,15),(43,1),(45,1),(11,2),(11,2),(0,10),(3,3),(9,2),(3,10),(0,2)] (by decide)

private theorem case42node34 : ¬Holds A [0,2,3,5,9,11,12,40,41] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (add_child (case42node33 hf hb hp avoid) (no_children A))
    [(11,2),(9,4),(9,4),(9,2),(5,7),(2,4),(3,3),(0,4),(3,10),(2,2),(5,19),(0,13),(0,2),(39,2),(0,0),(9,4),(9,2),(5,7),(2,4),(0,2)] (by decide)

private theorem case42node35 : ¬Holds A [0,2,3,5,9,11,40,41] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case42node34 hf hb hp avoid) (no_children A))
    [(9,2),(0,0),(2,4),(3,3),(0,4),(3,7),(2,2),(5,7),(0,10),(0,2),(2,10),(2,4),(0,4),(2,2),(0,4),(3,7)] (by decide)

private theorem case42node36 : ¬Holds A [0,2,3,5,11,15,40,41] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,3),(2,2),(9,4),(0,6),(0,2),(12,4),(2,2),(2,2),(3,7)] (by decide)

private theorem case42node37 : ¬Holds A [0,2,3,5,11,40,41] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case42node35 hf hb hp avoid) (add_child (case42node36 hf hb hp avoid) (no_children A)))
    [(3,3),(0,4),(0,0),(2,2),(1,0),(5,7),(0,2),(2,20),(0,4),(0,0),(0,2)] (by decide)

private theorem case42node38 : ¬Holds A [0,2,3,5,19,27,40,41] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (no_children A)
    [(2,4),(3,3),(0,4),(3,9),(2,2),(13,15),(14,14),(0,2),(5,12),(5,2),(2,2),(3,9),(2,2)] (by decide)

private theorem case42node39 : ¬Holds A [0,2,3,5,40,41] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (add_child (case42node37 hf hb hp avoid) (add_child (case42node38 hf hb hp avoid) (no_children A)))
    [(0,0),(0,6),(5,5),(2,4),(3,3),(0,4),(5,19),(2,2),(1,0),(0,21),(0,2),(3,20),(0,6),(3,3),(2,4),(3,3),(0,2)] (by decide)

private theorem case42node40 : ¬Holds A [0,2,3,5,41] := by
  exact hinted_branch hf hb (hp 40 (by decide)) (add_child (case42node32 hf hb hp avoid) (add_child (case42node39 hf hb hp avoid) (no_children A)))
    [(1,0),(42,1),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(0,0),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1)] (by decide)

private theorem case42node41 : ¬Holds A [0,2,3,8,9,11,12,17,41] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(11,2),(8,4),(9,4),(8,2),(3,10),(11,7),(7,2),(0,4),(2,4),(2,2),(11,7),(0,13),(0,2),(8,10),(8,4),(9,4),(7,2),(2,4),(0,10),(0,2)] (by decide)

private theorem case42node42 : ¬Holds A [0,2,3,8,9,11,12,41] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case42node41 hf hb hp avoid) (no_children A))
    [(7,2),(0,4),(2,4),(2,2),(9,4),(0,0),(0,2),(8,4),(0,4),(2,4),(0,2)] (by decide)

private theorem case42node43 : ¬Holds A [0,2,3,8,11,12,41] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case42node42 hf hb hp avoid) (no_children A))
    [(10,2),(0,0),(8,4),(11,2),(0,4),(2,4),(2,2),(0,13),(11,16),(0,2),(2,10),(0,0),(0,4),(2,2),(0,4),(2,4)] (by decide)

private theorem case42node44 : ¬Holds A [0,2,3,8,12,41] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case42node43 hf hb hp avoid) (no_children A))
    [(2,4),(2,2),(7,2),(0,0),(0,2),(8,3),(2,2),(0,2)] (by decide)

private theorem case42node45 : ¬Holds A [0,2,3,41] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case42node40 hf hb hp avoid) (add_child (case42node44 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case42node46 : ¬Holds A [0,41] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case42node21 hf hb hp avoid) (add_child (case42node45 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case42node47 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 41 (by decide)) (add_child (case42node46 hf hb hp avoid) (no_children A))
    [(0,0),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(42,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1)] (by decide)

private theorem case42node48 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case42node47 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified42 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 42))
    (hp : ∀ x<42, Protected A x) : ∃ s∈boundaryCatalog 42, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case42node48 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 43)) (hp : ∀ x<43, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 43, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case43node0 : ¬Holds A [0,1,6,30,33,34,39,40,42] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (no_children A)
    [(0,7),(1,6),(6,5),(0,10),(0,9),(1,17),(18,7),(26,5),(28,7),(0,4),(0,2),(6,18),(30,4),(1,6),(6,3),(0,16),(4,3),(0,2),(6,13)] (by decide)

private theorem case43node1 : ¬Holds A [0,1,30,33,34,39,40,42] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (add_child (case43node0 hf hb hp avoid) (no_children A))
    [(18,13),(20,11),(20,11),(15,10),(22,5),(23,6),(24,10),(32,2),(26,5),(27,4),(38,2),(29,6),(0,0),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(1,17),(20,11),(12,10),(14,9),(13,11),(0,7),(11,15),(0,2),(27,4)] (by decide)

private theorem case43node2 : ¬Holds A [0,1,30,34,39,40,42] := by
  exact hinted_branch hf hb (hp 33 (by decide)) (add_child (case43node1 hf hb hp avoid) (no_children A))
    [(0,0),(30,3),(35,3),(36,4),(39,2),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(30,2),(29,2),(36,4),(34,4),(38,2),(21,10),(26,5),(39,2),(0,16),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1)] (by decide)

private theorem case43node3 : ¬Holds A [0,1,3,4,10,24,31,37,39,40,42] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(0,13),(0,2),(4,7),(12,7),(3,2),(0,2),(9,16)] (by decide)

private theorem case43node4 : ¬Holds A [0,1,3,4,31,37,39,40,42] := by
  exact hinted_branch hf hb (hp 17 (by decide)) (add_child (case43node3 hf hb hp avoid) (no_children A))
    [(3,15),(1,16),(1,19),(23,9),(25,7),(22,10),(23,9),(0,0),(25,7),(35,3),(1,4),(0,4),(3,2),(43,1),(45,1),(47,1),(49,1),(51,1),(1,16),(1,19),(20,12),(3,19),(1,4),(3,2),(0,0),(25,7)] (by decide)

private theorem case43node5 : ¬Holds A [0,1,3,4,37,39,40,42] := by
  exact hinted_branch hf hb (hp 31 (by decide)) (add_child (case43node4 hf hb hp avoid) (no_children A))
    [(0,0),(32,6),(33,3),(34,4),(35,3),(39,2),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(32,6),(29,5),(34,4),(35,3),(36,4),(1,19),(37,2),(4,20),(4,10),(39,2),(3,18),(43,1),(44,1),(45,1),(46,1)] (by decide)

private theorem case43node6 : ¬Holds A [0,1,3,7,10,37,39,40,42] := by
  exact hinted_branch hf hb (hp 22 (by decide)) (no_children A)
    [(7,16),(7,17),(0,11),(1,10),(10,9),(27,6),(34,4),(36,4),(37,2),(7,4),(32,6),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(0,11),(0,11),(1,10),(10,5),(7,6),(16,13),(1,8),(0,4),(1,4),(0,2),(3,5)] (by decide)

private theorem case43node7 : ¬Holds A [0,1,3,8,12,37,39,40,42] := by
  exact hinted_branch hf hb (hp 24 (by decide)) (no_children A)
    [(0,13),(1,12),(12,15),(3,10),(32,6),(34,4),(36,4),(37,2),(8,5),(1,8),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(1,12),(12,15),(3,10),(8,5),(19,11),(18,13),(8,3),(8,5),(0,4),(34,4),(0,2),(36,4)] (by decide)

private theorem case43node8 : ¬Holds A [0,1,3,37,39,40,42] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case43node5 hf hb hp avoid) (add_child (case43node6 hf hb hp avoid) (add_child (case43node7 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case43node9 : ¬Holds A [0,1,4,6,9,10,13,15,37,39,40,42] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (no_children A)
    [(0,10),(13,3),(10,4),(9,7),(13,2),(9,15),(6,4),(9,2),(34,4),(36,4),(8,2),(1,4),(0,16),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(15,2),(13,2),(6,4),(13,2),(8,2),(6,4),(9,2),(0,2),(15,13)] (by decide)

private theorem case43node10 : ¬Holds A [0,1,4,6,9,10,37,39,40,42] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (add_child (case43node9 hf hb hp avoid) (no_children A))
    [(9,2),(6,4),(0,0),(8,2),(1,4),(4,7),(4,2),(0,10),(0,4),(0,2),(0,22),(4,19),(6,4),(1,4),(4,2),(0,4),(4,7)] (by decide)

private theorem case43node11 : ¬Holds A [0,1,4,6,9,37,39,40,42] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case43node10 hf hb hp avoid) (no_children A))
    [(4,3),(1,4),(6,4),(4,2),(6,4),(0,4),(0,2),(4,19),(9,16),(1,4),(0,0),(0,2),(6,4)] (by decide)

private theorem case43node12 : ¬Holds A [0,1,4,6,37,39,40,42] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case43node11 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case43node13 : ¬Holds A [0,1,37,39,40,42] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case43node8 hf hb hp avoid) (add_child (case43node5 hf hb hp avoid) (add_child (case43node12 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case43node14 : ¬Holds A [0,1,39,40,42] := by
  exact hinted_branch hf hb (hp 38 (by decide)) (add_child (case43node2 hf hb hp avoid) (add_child (case43node13 hf hb hp avoid) (no_children A)))
    [(38,2),(1,0),(36,4),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(36,4),(36,4),(39,2),(0,0),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1)] (by decide)

private theorem case43node15 : ¬Holds A [0,1,3,4,9,13,41,42] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(3,7),(9,5),(9,5),(0,10),(9,3),(0,11),(13,15),(0,5),(1,4),(0,4),(3,2),(0,14),(13,15),(0,2),(43,1),(45,1),(4,6),(9,3),(0,10),(7,3),(3,2),(1,21),(0,5)] (by decide)

private theorem case43node16 : ¬Holds A [0,1,3,4,10,15,41,42] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case43node17 : ¬Holds A [0,1,3,4,41,42] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case43node15 hf hb hp avoid) (add_child (case43node16 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case43node18 : ¬Holds A [0,1,3,7,8,10,41,42] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(6,2),(1,3),(1,4),(7,2),(0,2),(3,5),(8,3),(3,2),(0,2),(7,2)] (by decide)

private theorem case43node19 : ¬Holds A [0,1,3,7,9,10,41,42] := by
  exact hinted_branch hf hb (hp 26 (by decide)) (no_children A)
    [(10,17),(9,17),(7,18),(23,10),(10,13),(31,6),(0,11),(40,2),(0,10),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(9,17),(7,18),(0,11),(0,10),(21,11),(0,8),(1,10),(0,10),(7,2),(0,4),(1,4),(0,2),(7,4)] (by decide)

private theorem case43node20 : ¬Holds A [0,1,3,7,10,41,42] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case43node18 hf hb hp avoid) (add_child (case43node19 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0),(0,4),(1,3),(1,4),(7,4),(0,2),(3,20),(7,18),(0,4),(0,4),(0,2),(1,4)] (by decide)

private theorem case43node21 : ¬Holds A [0,1,3,8,12,41,42] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(1,8),(12,3),(3,6),(3,10),(3,9),(8,3),(3,10),(3,20),(1,12),(0,4),(1,3),(0,5),(12,16),(0,2),(43,1),(45,1),(12,2),(11,2),(0,10),(3,5),(1,3),(3,10),(3,20)] (by decide)

private theorem case43node22 : ¬Holds A [0,1,3,41,42] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case43node17 hf hb hp avoid) (add_child (case43node20 hf hb hp avoid) (add_child (case43node21 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case43node23 : ¬Holds A [0,1,4,6,9,13,41,42] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (no_children A)
    [(13,15),(0,14),(1,13),(24,10),(4,20),(32,6),(9,13),(6,8),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(1,13),(1,13),(6,19),(4,20),(9,5),(9,7),(6,8),(9,3),(0,10),(1,4),(4,2),(0,4),(40,2)] (by decide)

private theorem case43node24 : ¬Holds A [0,1,4,6,9,10,15,41,42] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(6,5),(10,4),(6,4),(9,2),(0,10),(1,10),(8,2),(1,4),(0,16),(4,2),(6,10),(0,4),(0,2),(40,2),(15,14),(6,4),(6,4),(8,2),(0,10),(1,10),(0,2),(1,4)] (by decide)

private theorem case43node25 : ¬Holds A [0,1,4,6,9,41,42] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case43node23 hf hb hp avoid) (add_child (case43node24 hf hb hp avoid) (no_children A)))
    [(4,2),(1,4),(0,4),(0,2),(0,0),(1,0),(0,4),(0,4)] (by decide)

private theorem case43node26 : ¬Holds A [0,1,4,6,41,42] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case43node25 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case43node27 : ¬Holds A [0,1,41,42] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case43node22 hf hb hp avoid) (add_child (case43node17 hf hb hp avoid) (add_child (case43node26 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case43node28 : ¬Holds A [0,1,42] := by
  exact hinted_branch hf hb (hp 41 (by decide)) (add_child (case43node14 hf hb hp avoid) (add_child (case43node27 hf hb hp avoid) (no_children A)))
    [(1,0),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(0,0),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1)] (by decide)

private theorem case43node29 : ¬Holds A [0,2,3,5,9,30,34,39,40,42] := by
  exact hinted_branch hf hb (hp 24 (by decide)) (no_children A)
    [(9,16),(26,5),(26,3),(21,10),(28,3),(29,6),(36,4),(38,2),(30,3),(3,7),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(5,18),(22,5),(0,10),(28,7),(9,6),(0,10),(0,6),(30,3),(0,4),(2,2),(5,5),(36,4)] (by decide)

private theorem case43node30 : ¬Holds A [0,2,3,5,30,34,39,40,42] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (add_child (case43node29 hf hb hp avoid) (no_children A))
    [(0,0),(2,4),(3,3),(0,4),(0,18),(2,2),(21,10),(16,8),(0,2),(18,13),(3,3),(3,3),(0,4),(0,2)] (by decide)

private theorem case43node31 : ¬Holds A [0,2,3,5,9,37,39,40,42] := by
  exact hinted_branch hf hb (hp 24 (by decide)) (no_children A)
    [(9,16),(9,15),(5,18),(21,10),(32,6),(34,4),(36,4),(37,2),(32,6),(3,7),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(9,15),(3,18),(0,10),(2,8),(9,6),(0,10),(0,6),(2,4),(0,4),(2,2),(35,3),(36,4)] (by decide)

private theorem case43node32 : ¬Holds A [0,2,3,5,9,12,37,39,40,42] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(5,5),(0,10),(5,8),(0,6),(3,10),(2,4),(3,3),(0,4),(35,3),(2,2),(12,16),(39,2),(43,1),(45,1),(12,2),(11,2),(0,10),(3,3),(0,6),(3,10),(0,2)] (by decide)

private theorem case43node33 : ¬Holds A [0,2,3,5,12,18,37,39,40,42] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (no_children A)
    [(0,6),(0,10),(2,4),(3,3),(0,4),(12,4),(2,2),(12,7),(12,15),(0,2),(20,11),(2,4),(0,4),(2,2),(0,4),(12,4)] (by decide)

private theorem case43node34 : ¬Holds A [0,2,3,5,37,39,40,42] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case43node31 hf hb hp avoid) (add_child (case43node32 hf hb hp avoid) (add_child (case43node33 hf hb hp avoid) (no_children A))))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(2,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case43node35 : ¬Holds A [0,2,3,5,39,40,42] := by
  exact hinted_branch hf hb (hp 38 (by decide)) (add_child (case43node30 hf hb hp avoid) (add_child (case43node34 hf hb hp avoid) (no_children A)))
    [(38,2),(1,0),(36,4),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(36,4),(36,4),(39,2),(0,0),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1)] (by decide)

private theorem case43node36 : ¬Holds A [0,2,3,5,9,11,28,41,42] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(9,3),(9,4),(3,7),(9,2),(5,7),(2,4),(3,3),(0,4),(0,22),(2,2),(23,6),(28,8),(0,2),(11,16),(0,15),(3,7),(9,2),(5,7),(2,4),(0,2)] (by decide)

private theorem case43node37 : ¬Holds A [0,2,3,5,9,28,41,42] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case43node36 hf hb hp avoid) (no_children A))
    [(2,4),(3,3),(0,4),(0,15),(2,2),(5,5),(0,15),(0,2),(2,8),(5,2),(2,2),(0,0),(2,2)] (by decide)

private theorem case43node38 : ¬Holds A [0,2,3,5,9,27,39,41,42] := by
  exact hinted_branch hf hb (hp 25 (by decide)) (no_children A)
    [(9,17),(9,16),(5,19),(5,18),(21,7),(5,16),(37,3),(0,10),(27,7),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(9,16),(3,19),(5,18),(5,13),(3,7),(5,5),(0,10),(27,7),(3,3),(3,7),(36,4),(0,2)] (by decide)

private theorem case43node39 : ¬Holds A [0,2,3,5,9,41,42] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case43node37 hf hb hp avoid) (add_child (case43node38 hf hb hp avoid) (no_children A)))
    [(3,7),(2,8),(5,5),(0,10),(3,9),(0,6),(0,22),(2,4),(3,3),(0,4),(9,17),(2,2),(1,0),(0,0),(43,1),(45,1),(5,5),(9,3),(0,10),(3,3),(0,6),(0,22),(0,2)] (by decide)

private theorem case43node40 : ¬Holds A [0,2,3,5,9,12,41,42] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (no_children A)
    [(0,10),(5,8),(12,5),(9,4),(2,11),(5,5),(0,13),(9,17),(0,6),(12,16),(2,4),(40,2),(0,4),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(2,8),(12,3),(9,4),(10,3),(2,4),(0,4),(2,2),(0,6),(12,16)] (by decide)

private theorem case43node41 : ¬Holds A [0,2,3,5,12,18,41,42] := by
  exact hinted_branch hf hb (hp 31 (by decide)) (no_children A)
    [(5,14),(18,13),(29,7),(2,17),(12,16),(0,19),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(18,13),(3,16),(2,17),(12,16),(3,10),(5,8),(12,7),(12,4),(40,2),(3,10),(0,10),(43,1),(44,1),(45,1),(46,1)] (by decide)

private theorem case43node42 : ¬Holds A [0,2,3,5,41,42] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case43node39 hf hb hp avoid) (add_child (case43node40 hf hb hp avoid) (add_child (case43node41 hf hb hp avoid) (no_children A))))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(2,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case43node43 : ¬Holds A [0,2,3,5,42] := by
  exact hinted_branch hf hb (hp 41 (by decide)) (add_child (case43node35 hf hb hp avoid) (add_child (case43node42 hf hb hp avoid) (no_children A)))
    [(1,0),(43,1),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(0,0),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1)] (by decide)

private theorem case43node44 : ¬Holds A [0,2,3,8,9,11,12,17,42] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(11,2),(8,4),(9,4),(8,2),(3,10),(11,7),(7,2),(0,4),(2,4),(2,2),(11,7),(0,13),(0,2),(8,10),(8,4),(9,4),(7,2),(2,4),(0,10),(0,2)] (by decide)

private theorem case43node45 : ¬Holds A [0,2,3,8,9,11,12,42] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case43node44 hf hb hp avoid) (no_children A))
    [(7,2),(0,4),(2,4),(2,2),(9,4),(0,0),(0,2),(8,4),(0,4),(2,4),(0,2)] (by decide)

private theorem case43node46 : ¬Holds A [0,2,3,8,11,12,42] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (add_child (case43node45 hf hb hp avoid) (no_children A))
    [(0,0),(10,2),(11,2),(0,4),(11,2),(2,2),(3,10),(8,5),(0,2),(12,16),(10,2),(3,3),(0,4),(0,2)] (by decide)

private theorem case43node47 : ¬Holds A [0,2,3,8,12,42] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case43node46 hf hb hp avoid) (no_children A))
    [(2,4),(2,2),(7,2),(0,0),(0,2),(8,3),(2,2),(0,2)] (by decide)

private theorem case43node48 : ¬Holds A [0,2,3,42] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case43node43 hf hb hp avoid) (add_child (case43node47 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case43node49 : ¬Holds A [0,42] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case43node28 hf hb hp avoid) (add_child (case43node48 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case43node50 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 42 (by decide)) (add_child (case43node49 hf hb hp avoid) (no_children A))
    [(0,0),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(43,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1)] (by decide)

private theorem case43node51 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case43node50 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified43 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 43))
    (hp : ∀ x<43, Protected A x) : ∃ s∈boundaryCatalog 43, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case43node51 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 44)) (hp : ∀ x<44, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 44, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case44node0 : ¬Holds A [0,1,28,31,35,40,41,43] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(13,16),(15,14),(15,14),(1,10),(21,8),(18,6),(25,4),(27,5),(29,7),(22,10),(31,3),(0,2),(25,4),(39,2),(0,15),(15,14),(16,13),(1,5),(8,11),(7,13)] (by decide)

private theorem case44node1 : ¬Holds A [0,1,31,35,40,41,43] := by
  exact hinted_branch hf hb (hp 28 (by decide)) (add_child (case44node0 hf hb hp avoid) (no_children A))
    [(0,0),(29,2),(30,2),(25,10),(32,5),(31,3),(22,10),(40,2),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(27,3),(30,6),(22,10),(24,9),(31,3),(22,10),(21,11),(31,6),(37,4),(35,4),(39,2),(1,16),(0,2),(40,2)] (by decide)

private theorem case44node2 : ¬Holds A [0,1,3,16,24,38,40,41,43] := by
  exact hinted_branch hf hb (hp 20 (by decide)) (no_children A)
    [(16,5),(16,4),(3,20),(3,21),(16,13),(0,16),(26,7),(27,8),(36,3),(3,14),(10,15),(40,2),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(18,4),(3,20),(3,21),(0,13),(10,15),(0,9),(0,4),(0,13),(0,2),(10,15)] (by decide)

private theorem case44node3 : ¬Holds A [0,1,3,32,34,38,40,41,43] := by
  exact hinted_branch hf hb (hp 17 (by decide)) (no_children A)
    [(0,18),(0,17),(21,12),(14,10),(25,10),(22,6),(23,10),(24,8),(32,2),(32,4),(34,4),(38,2),(1,3),(30,3),(45,1),(47,1),(49,1),(51,1),(0,17),(0,20),(0,21),(21,12),(12,11),(1,3),(24,9),(25,10)] (by decide)

private theorem case44node4 : ¬Holds A [0,1,3,32,38,40,41,43] := by
  exact hinted_branch hf hb (hp 34 (by decide)) (add_child (case44node3 hf hb hp avoid) (no_children A))
    [(0,0),(36,3),(36,3),(37,4),(40,2),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(32,4),(36,3),(37,4),(26,7),(38,2),(3,20),(0,21),(40,2),(0,17),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1)] (by decide)

private theorem case44node5 : ¬Holds A [0,1,3,38,40,41,43] := by
  exact hinted_branch hf hb (hp 32 (by decide)) (add_child (case44node2 hf hb hp avoid) (add_child (case44node4 hf hb hp avoid) (no_children A)))
    [(1,0),(33,6),(34,3),(35,4),(36,3),(40,2),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(33,6),(30,5),(35,4),(36,3),(37,4),(0,21),(38,2),(0,0),(3,21),(40,2),(1,21),(44,1),(45,1),(46,1),(47,1),(48,1)] (by decide)

private theorem case44node6 : ¬Holds A [0,1,3,4,10,28,38,40,41,43] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (no_children A)
    [(3,2),(0,4),(1,4),(0,2),(13,16),(15,14),(0,4),(1,4)] (by decide)

private theorem case44node7 : ¬Holds A [0,1,3,4,38,40,41,43] := by
  exact hinted_branch hf hb (hp 19 (by decide)) (add_child (case44node6 hf hb hp avoid) (no_children A))
    [(0,20),(4,18),(4,18),(4,19),(3,13),(4,11),(1,13),(33,6),(35,4),(37,4),(38,2),(0,5),(1,4),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(0,21),(4,18),(4,10),(3,21),(4,6),(1,4),(3,2),(11,17),(0,0)] (by decide)

private theorem case44node8 : ¬Holds A [0,1,4,6,9,10,38,40,41,43] := by
  exact hinted_branch hf hb (hp 23 (by decide)) (no_children A)
    [(6,18),(10,15),(10,16),(20,10),(1,10),(28,6),(35,4),(37,4),(38,2),(6,5),(33,6),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(10,15),(1,10),(1,9),(1,10),(0,10),(9,2),(4,7),(1,4),(4,2),(0,4),(6,4)] (by decide)

private theorem case44node9 : ¬Holds A [0,1,4,6,9,38,40,41,43] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case44node8 hf hb hp avoid) (no_children A))
    [(0,0),(6,4),(4,3),(1,4),(4,6),(4,2),(6,17),(0,4),(0,2),(0,20),(20,11),(4,3),(4,3),(1,4),(0,2),(4,2)] (by decide)

private theorem case44node10 : ¬Holds A [0,1,4,6,38,40,41,43] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case44node9 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case44node11 : ¬Holds A [0,1,38,40,41,43] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case44node5 hf hb hp avoid) (add_child (case44node7 hf hb hp avoid) (add_child (case44node10 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case44node12 : ¬Holds A [0,1,40,41,43] := by
  exact hinted_branch hf hb (hp 39 (by decide)) (add_child (case44node1 hf hb hp avoid) (add_child (case44node11 hf hb hp avoid) (no_children A)))
    [(39,2),(1,0),(37,4),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(37,4),(37,4),(40,2),(0,0),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1)] (by decide)

private theorem case44node13 : ¬Holds A [0,1,3,4,9,10,12,13,42,43] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(12,2),(9,4),(10,4),(9,2),(0,10),(1,10),(8,2),(1,4),(0,4),(3,2),(0,13),(1,13),(0,2),(12,16),(13,16),(9,4),(10,4),(8,2),(0,4),(1,10),(0,2),(1,4)] (by decide)

private theorem case44node14 : ¬Holds A [0,1,3,4,9,10,13,42,43] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case44node13 hf hb hp avoid) (no_children A))
    [(8,2),(1,4),(0,4),(3,2),(10,4),(0,10),(0,2),(3,7),(10,4),(0,4),(0,4),(0,2),(0,0)] (by decide)

private theorem case44node15 : ¬Holds A [0,1,3,4,9,13,19,42,43] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(13,4),(17,2),(18,2),(4,10),(4,9),(9,3),(1,10),(3,11),(0,5),(1,4),(0,4),(3,2),(13,16),(9,11),(44,1),(46,1),(48,1),(13,2),(12,2),(1,10),(0,5),(9,3),(1,10),(0,2),(0,5)] (by decide)

private theorem case44node16 : ¬Holds A [0,1,3,4,9,13,42,43] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case44node14 hf hb hp avoid) (add_child (case44node15 hf hb hp avoid) (no_children A)))
    [(1,4),(4,3),(3,2),(0,0),(9,3),(0,2),(1,0),(4,6),(3,2),(3,2),(0,0)] (by decide)

private theorem case44node17 : ¬Holds A [0,1,3,4,10,15,42,43] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case44node18 : ¬Holds A [0,1,3,4,42,43] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case44node16 hf hb hp avoid) (add_child (case44node17 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case44node19 : ¬Holds A [0,1,3,7,9,10,12,42,43] := by
  exact hinted_branch hf hb (hp 17 (by decide)) (no_children A)
    [(7,6),(0,10),(9,4),(10,3),(7,4),(12,16),(9,2),(0,13),(7,19),(7,2),(12,16),(0,4),(41,2),(1,4),(45,1),(47,1),(49,1),(51,1),(9,4),(7,4),(9,2),(7,4),(1,22),(9,2),(0,13),(7,19)] (by decide)

private theorem case44node20 : ¬Holds A [0,1,3,7,10,15,42,43] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(1,3),(1,4),(9,4),(0,2),(3,5),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case44node21 : ¬Holds A [0,1,3,7,10,42,43] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (add_child (case44node19 hf hb hp avoid) (add_child (case44node20 hf hb hp avoid) (no_children A)))
    [(3,5),(7,4),(7,4),(0,8),(1,10),(0,4),(1,3),(1,4),(1,10),(0,2),(0,22),(1,22),(0,0),(7,4),(1,3),(1,0),(0,4)] (by decide)

private theorem case44node22 : ¬Holds A [0,1,3,7,8,12,42,43] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (no_children A)
    [(7,2),(10,2),(11,2),(6,2),(1,3),(1,4),(1,8),(0,2),(7,6),(12,16),(8,3),(1,3),(6,2),(1,3)] (by decide)

private theorem case44node23 : ¬Holds A [0,1,3,8,12,42,43] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case44node22 hf hb hp avoid) (no_children A))
    [(1,3),(6,2),(7,2),(0,2),(3,6),(8,3),(4,3),(0,0)] (by decide)

private theorem case44node24 : ¬Holds A [0,1,3,42,43] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case44node18 hf hb hp avoid) (add_child (case44node21 hf hb hp avoid) (add_child (case44node23 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case44node25 : ¬Holds A [0,1,4,6,9,10,13,15,42,43] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(10,4),(13,3),(13,2),(1,10),(6,4),(9,2),(4,10),(0,16),(8,2),(1,4),(4,12),(4,2),(13,16),(0,4),(44,1),(46,1),(48,1),(13,2),(12,2),(1,10),(8,2),(9,2),(4,10),(0,2),(8,2)] (by decide)

private theorem case44node26 : ¬Holds A [0,1,4,6,9,10,42,43] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (add_child (case44node25 hf hb hp avoid) (no_children A))
    [(9,2),(6,4),(0,0),(8,2),(1,4),(4,7),(4,2),(0,10),(0,4),(0,2),(0,22),(1,22),(6,4),(1,4),(4,2),(0,4),(4,7)] (by decide)

private theorem case44node27 : ¬Holds A [0,1,4,6,9,42,43] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case44node26 hf hb hp avoid) (no_children A))
    [(4,3),(1,4),(6,4),(4,2),(6,4),(0,4),(0,2),(1,22),(6,19),(1,4),(0,0),(0,2),(6,4)] (by decide)

private theorem case44node28 : ¬Holds A [0,1,4,6,42,43] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case44node27 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case44node29 : ¬Holds A [0,1,42,43] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case44node24 hf hb hp avoid) (add_child (case44node18 hf hb hp avoid) (add_child (case44node28 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case44node30 : ¬Holds A [0,1,43] := by
  exact hinted_branch hf hb (hp 42 (by decide)) (add_child (case44node12 hf hb hp avoid) (add_child (case44node29 hf hb hp avoid) (no_children A)))
    [(1,0),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(0,0),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1)] (by decide)

private theorem case44node31 : ¬Holds A [0,2,3,5,9,11,40,41,43] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(2,8),(3,7),(0,10),(9,3),(2,10),(11,16),(9,2),(5,19),(2,4),(3,3),(0,4),(11,17),(2,2),(40,2),(44,1),(46,1),(48,1),(11,4),(0,10),(9,2),(2,4),(0,4),(2,2),(5,19),(2,4)] (by decide)

private theorem case44node32 : ¬Holds A [0,2,3,5,11,40,41,43] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (add_child (case44node31 hf hb hp avoid) (no_children A))
    [(0,0),(2,4),(3,3),(0,4),(5,7),(2,2),(2,20),(5,19),(0,2),(11,17),(3,3),(3,3),(0,4),(0,2)] (by decide)

private theorem case44node33 : ¬Holds A [0,2,3,5,19,27,40,41,43] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (no_children A)
    [(2,4),(3,3),(0,4),(3,9),(2,2),(13,15),(14,14),(0,2),(5,12),(5,2),(2,2),(3,9),(2,2)] (by decide)

private theorem case44node34 : ¬Holds A [0,2,3,5,40,41,43] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (add_child (case44node32 hf hb hp avoid) (add_child (case44node33 hf hb hp avoid) (no_children A)))
    [(0,0),(0,6),(5,5),(2,4),(3,3),(0,4),(5,19),(2,2),(1,0),(0,21),(0,2),(3,20),(0,6),(3,3),(2,4),(3,3),(0,2)] (by decide)

private theorem case44node35 : ¬Holds A [0,2,3,5,9,12,25,35,42,43] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(5,5),(9,4),(9,4),(0,6),(17,5),(2,4),(3,3),(0,4),(21,5),(2,2),(23,11),(0,13),(0,2),(35,5),(3,12),(9,4),(3,3),(9,9),(2,4),(0,2)] (by decide)

private theorem case44node36 : ¬Holds A [0,2,3,5,9,12,42,43] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case44node35 hf hb hp avoid) (no_children A))
    [(9,4),(12,3),(5,5),(0,10),(5,8),(0,6),(3,10),(2,4),(3,3),(0,4),(0,0),(2,2),(12,16),(41,2),(0,2),(45,1),(12,2),(11,2),(0,10),(3,3),(0,6),(3,10),(0,2)] (by decide)

private theorem case44node37 : ¬Holds A [0,2,3,5,9,42,43] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (add_child (case44node36 hf hb hp avoid) (no_children A))
    [(0,0),(9,3),(0,6),(3,7),(2,4),(3,3),(0,4),(9,18),(2,2),(0,22),(22,11),(0,2),(5,20),(9,2),(8,2),(0,4),(2,2),(3,3),(0,4)] (by decide)

private theorem case44node38 : ¬Holds A [0,2,3,5,12,17,18,42,43] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (no_children A)
    [(5,7),(0,6),(13,3),(2,4),(17,2),(16,2),(3,21),(2,2),(17,2),(5,13),(0,2),(12,6),(0,6),(3,3),(2,4),(3,3),(0,2)] (by decide)

private theorem case44node39 : ¬Holds A [0,2,3,5,12,18,42,43] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case44node38 hf hb hp avoid) (no_children A))
    [(3,3),(0,4),(0,10),(2,2),(12,4),(0,0),(0,2),(3,10),(0,4),(0,10),(0,2)] (by decide)

private theorem case44node40 : ¬Holds A [0,2,3,5,42,43] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case44node37 hf hb hp avoid) (add_child (case44node36 hf hb hp avoid) (add_child (case44node39 hf hb hp avoid) (no_children A))))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(2,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case44node41 : ¬Holds A [0,2,3,5,43] := by
  exact hinted_branch hf hb (hp 42 (by decide)) (add_child (case44node34 hf hb hp avoid) (add_child (case44node40 hf hb hp avoid) (no_children A)))
    [(1,0),(44,1),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(0,0),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1)] (by decide)

private theorem case44node42 : ¬Holds A [0,2,3,8,9,11,12,43] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(11,2),(8,4),(9,4),(8,2),(3,10),(0,10),(7,2),(0,4),(2,4),(2,2),(23,11),(0,13),(0,2),(9,18),(8,4),(9,4),(7,2),(2,4),(0,10),(0,2)] (by decide)

private theorem case44node43 : ¬Holds A [0,2,3,8,11,12,43] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (add_child (case44node42 hf hb hp avoid) (no_children A))
    [(0,0),(10,2),(11,2),(0,4),(11,2),(2,2),(3,10),(8,5),(0,2),(11,17),(10,2),(3,3),(0,4),(0,2)] (by decide)

private theorem case44node44 : ¬Holds A [0,2,3,8,12,43] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case44node43 hf hb hp avoid) (no_children A))
    [(2,4),(2,2),(7,2),(0,0),(0,2),(8,3),(2,2),(0,2)] (by decide)

private theorem case44node45 : ¬Holds A [0,2,3,43] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case44node41 hf hb hp avoid) (add_child (case44node44 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case44node46 : ¬Holds A [0,43] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case44node30 hf hb hp avoid) (add_child (case44node45 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case44node47 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 43 (by decide)) (add_child (case44node46 hf hb hp avoid) (no_children A))
    [(0,0),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(44,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1)] (by decide)

private theorem case44node48 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case44node47 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified44 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 44))
    (hp : ∀ x<44, Protected A x) : ∃ s∈boundaryCatalog 44, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case44node48 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 45)) (hp : ∀ x<45, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 45, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case45node0 : ¬Holds A [0,1,9,27,32,33,36,41,42,44] := by
  exact hinted_branch hf hb (hp 17 (by decide)) (no_children A)
    [(1,9),(0,10),(9,7),(14,10),(21,7),(22,6),(23,10),(31,2),(25,9),(26,10),(33,5),(33,4),(1,5),(41,2),(45,1),(47,1),(49,1),(51,1),(0,10),(13,15),(20,13),(21,7),(22,6),(1,5),(24,10),(25,9)] (by decide)

private theorem case45node1 : ¬Holds A [0,1,32,33,36,41,42,44] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (add_child (case45node0 hf hb hp avoid) (no_children A))
    [(0,19),(20,13),(22,11),(15,10),(22,11),(28,5),(30,4),(25,9),(32,2),(0,0),(38,4),(40,2),(30,4),(31,2),(46,1),(48,1),(50,1),(52,1),(54,1),(0,17),(20,13),(1,21),(22,11),(23,10),(0,7),(25,9),(0,2),(0,0)] (by decide)

private theorem case45node2 : ¬Holds A [0,1,32,36,41,42,44] := by
  exact hinted_branch hf hb (hp 39 (by decide)) (add_child (case45node1 hf hb hp avoid) (no_children A))
    [(36,4),(40,2),(41,2),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(36,2),(35,2),(0,0),(41,2),(32,3),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1)] (by decide)

private theorem case45node3 : ¬Holds A [0,1,3,4,15,33,39,41,42,44] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (no_children A)
    [(3,16),(15,3),(22,12),(15,10),(4,12),(23,6),(15,10),(25,8),(34,6),(33,4),(38,4),(39,2),(0,4),(3,2),(46,1),(48,1),(50,1),(52,1),(54,1),(15,2),(14,2),(3,10),(22,12),(0,5),(0,4),(25,9),(0,2),(3,7)] (by decide)

private theorem case45node4 : ¬Holds A [0,1,3,4,39,41,42,44] := by
  exact hinted_branch hf hb (hp 24 (by decide)) (add_child (case45node3 hf hb hp avoid) (no_children A))
    [(4,21),(4,20),(3,20),(21,10),(20,13),(29,6),(36,4),(38,4),(39,2),(0,0),(34,6),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(3,20),(1,20),(3,19),(4,13),(19,11),(18,13),(3,8),(0,5),(0,4),(34,6),(0,2),(36,4)] (by decide)

private theorem case45node5 : ¬Holds A [0,1,3,7,10,39,41,42,44] := by
  exact hinted_branch hf hb (hp 26 (by decide)) (no_children A)
    [(10,17),(10,18),(7,18),(23,10),(34,6),(36,4),(38,4),(39,2),(34,6),(3,8),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(7,18),(7,18),(0,11),(18,13),(21,11),(0,8),(1,10),(34,6),(3,8),(0,4),(37,3),(0,2),(7,4)] (by decide)

private theorem case45node6 : ¬Holds A [0,1,3,8,12,39,41,42,44] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(1,8),(12,3),(3,6),(3,10),(3,9),(8,3),(3,10),(3,20),(23,9),(0,4),(1,3),(37,3),(12,16),(0,2),(41,2),(45,1),(12,2),(11,2),(0,10),(3,5),(1,3),(3,10),(3,20)] (by decide)

private theorem case45node7 : ¬Holds A [0,1,3,39,41,42,44] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case45node4 hf hb hp avoid) (add_child (case45node5 hf hb hp avoid) (add_child (case45node6 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case45node8 : ¬Holds A [0,1,4,6,39,41,42,44] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (no_children A)
    [(1,21),(1,20),(4,20),(6,19),(17,13),(6,11),(27,7),(28,8),(37,3),(0,7),(1,6),(41,2),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(1,20),(4,20),(6,10),(1,13),(1,6),(15,13),(1,4),(4,2),(0,4),(1,6)] (by decide)

private theorem case45node9 : ¬Holds A [0,1,39,41,42,44] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case45node7 hf hb hp avoid) (add_child (case45node4 hf hb hp avoid) (add_child (case45node8 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case45node10 : ¬Holds A [0,1,41,42,44] := by
  exact hinted_branch hf hb (hp 40 (by decide)) (add_child (case45node2 hf hb hp avoid) (add_child (case45node9 hf hb hp avoid) (no_children A)))
    [(40,2),(1,0),(38,4),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(38,4),(38,4),(41,2),(0,0),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1)] (by decide)

private theorem case45node11 : ¬Holds A [0,1,3,4,9,13,16,43,44] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (no_children A)
    [(1,4),(4,3),(3,2),(10,4),(9,3),(0,2),(13,4),(4,6),(3,2),(3,2),(10,4)] (by decide)

private theorem case45node12 : ¬Holds A [0,1,3,4,9,13,43,44] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (add_child (case45node11 hf hb hp avoid) (no_children A))
    [(0,0),(13,3),(4,6),(4,10),(4,9),(9,3),(4,10),(3,11),(0,5),(1,4),(0,4),(3,2),(13,16),(42,2),(0,2),(46,1),(48,1),(13,2),(12,2),(1,10),(0,5),(9,3),(4,10),(0,2),(0,5)] (by decide)

private theorem case45node13 : ¬Holds A [0,1,3,4,10,15,43,44] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case45node14 : ¬Holds A [0,1,3,4,43,44] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case45node12 hf hb hp avoid) (add_child (case45node13 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case45node15 : ¬Holds A [0,1,3,7,10,16,28,43,44] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (no_children A)
    [(12,17),(7,4),(0,8),(3,7),(0,9),(10,7),(0,4),(1,3),(1,4),(16,15),(0,2),(3,21),(28,9),(7,4),(0,8),(0,4),(1,4),(0,2),(0,4)] (by decide)

private theorem case45node16 : ¬Holds A [0,1,3,7,10,16,28,34,43,44] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (no_children A)
    [(12,17),(7,4),(0,8),(3,7),(0,9),(10,7),(0,4),(1,3),(1,4),(16,15),(0,2),(3,21),(28,9),(7,4),(0,8),(0,4),(1,4),(0,2),(0,4)] (by decide)

private theorem case45node17 : ¬Holds A [0,1,3,7,10,43,44] := by
  exact hinted_branch hf hb (hp 22 (by decide)) (add_child (case45node15 hf hb hp avoid) (add_child (case45node16 hf hb hp avoid) (no_children A)))
    [(1,22),(3,21),(0,11),(1,10),(10,9),(3,8),(1,0),(29,8),(0,8),(7,4),(42,2),(3,5),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(0,11),(0,11),(1,10),(10,5),(7,6),(0,0),(1,8),(0,4),(1,4),(0,2),(3,5)] (by decide)

private theorem case45node18 : ¬Holds A [0,1,3,7,8,12,43,44] := by
  exact hinted_branch hf hb (hp 22 (by decide)) (no_children A)
    [(1,22),(3,10),(0,13),(12,17),(8,19),(7,6),(8,5),(1,8),(0,8),(3,6),(42,2),(3,5),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(3,10),(12,7),(8,5),(0,8),(7,6),(8,3),(1,8),(6,2),(1,4),(0,2),(3,5)] (by decide)

private theorem case45node19 : ¬Holds A [0,1,3,8,12,43,44] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case45node18 hf hb hp avoid) (no_children A))
    [(1,3),(6,2),(7,2),(0,2),(3,6),(8,3),(4,3),(0,0)] (by decide)

private theorem case45node20 : ¬Holds A [0,1,3,43,44] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case45node14 hf hb hp avoid) (add_child (case45node17 hf hb hp avoid) (add_child (case45node19 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case45node21 : ¬Holds A [0,1,4,6,9,10,43,44] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(6,5),(10,4),(6,4),(9,2),(0,10),(1,10),(8,2),(1,4),(1,22),(4,2),(24,11),(0,4),(0,2),(10,18),(42,2),(6,4),(6,4),(8,2),(0,10),(1,10),(0,2),(1,4)] (by decide)

private theorem case45node22 : ¬Holds A [0,1,4,6,9,43,44] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case45node21 hf hb hp avoid) (no_children A))
    [(4,3),(1,4),(6,4),(4,2),(6,4),(0,4),(0,2),(1,22),(4,21),(1,4),(0,0),(0,2),(6,4)] (by decide)

private theorem case45node23 : ¬Holds A [0,1,4,6,43,44] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case45node22 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case45node24 : ¬Holds A [0,1,43,44] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case45node20 hf hb hp avoid) (add_child (case45node14 hf hb hp avoid) (add_child (case45node23 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case45node25 : ¬Holds A [0,1,44] := by
  exact hinted_branch hf hb (hp 43 (by decide)) (add_child (case45node10 hf hb hp avoid) (add_child (case45node24 hf hb hp avoid) (no_children A)))
    [(1,0),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(0,0),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1)] (by decide)

private theorem case45node26 : ¬Holds A [0,2,3,5,9,32,36,41,42,44] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(3,7),(2,8),(5,5),(0,10),(3,9),(0,6),(0,22),(2,4),(3,3),(0,4),(9,17),(2,2),(36,4),(28,5),(0,2),(45,1),(5,5),(9,3),(0,10),(3,3),(0,6),(0,22),(0,2)] (by decide)

private theorem case45node27 : ¬Holds A [0,2,3,5,32,36,41,42,44] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (add_child (case45node26 hf hb hp avoid) (no_children A))
    [(0,0),(2,4),(3,3),(0,4),(2,16),(2,2),(0,22),(23,10),(0,2),(18,10),(3,3),(3,3),(0,4),(0,2)] (by decide)

private theorem case45node28 : ¬Holds A [0,2,3,5,9,39,41,42,44] := by
  exact hinted_branch hf hb (hp 24 (by decide)) (no_children A)
    [(9,16),(9,17),(5,18),(21,10),(20,13),(29,6),(36,4),(38,4),(39,2),(3,7),(34,6),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(9,17),(5,18),(0,10),(2,8),(9,6),(0,10),(0,6),(2,4),(0,4),(2,2),(5,5),(36,4)] (by decide)

private theorem case45node29 : ¬Holds A [0,2,3,5,9,12,39,41,42,44] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(5,5),(0,10),(5,8),(0,6),(3,10),(2,4),(3,3),(0,4),(9,17),(2,2),(12,16),(12,17),(0,2),(45,1),(12,2),(11,2),(0,10),(3,3),(0,6),(3,10),(0,2)] (by decide)

private theorem case45node30 : ¬Holds A [0,2,3,5,12,18,39,41,42,44] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (no_children A)
    [(12,16),(12,17),(5,14),(12,7),(31,5),(37,3),(3,10),(34,6),(41,2),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(12,17),(5,19),(18,4),(5,8),(12,6),(12,4),(34,6),(5,8),(36,4),(3,3),(38,4),(12,4),(0,2)] (by decide)

private theorem case45node31 : ¬Holds A [0,2,3,5,39,41,42,44] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case45node28 hf hb hp avoid) (add_child (case45node29 hf hb hp avoid) (add_child (case45node30 hf hb hp avoid) (no_children A))))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(2,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case45node32 : ¬Holds A [0,2,3,5,41,42,44] := by
  exact hinted_branch hf hb (hp 40 (by decide)) (add_child (case45node27 hf hb hp avoid) (add_child (case45node31 hf hb hp avoid) (no_children A)))
    [(40,2),(1,0),(38,4),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(38,4),(38,4),(41,2),(0,0),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1)] (by decide)

private theorem case45node33 : ¬Holds A [0,2,3,5,9,11,12,43,44] := by
  exact hinted_branch hf hb (hp 28 (by decide)) (no_children A)
    [(12,17),(11,17),(9,18),(25,10),(0,13),(33,6),(2,11),(42,2),(2,10),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(11,17),(0,13),(2,11),(2,10),(0,10),(2,8),(3,10),(2,10),(9,2),(2,4),(0,4),(2,2),(9,4),(42,2)] (by decide)

private theorem case45node34 : ¬Holds A [0,2,3,5,9,20,30,43,44] := by
  exact hinted_branch hf hb (hp 22 (by decide)) (no_children A)
    [(0,23),(5,20),(9,18),(20,6),(0,10),(20,13),(2,8),(3,7),(2,19),(5,5),(42,2),(2,10),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(3,21),(18,7),(20,6),(14,7),(17,14),(0,6),(2,4),(0,4),(2,2),(20,13),(2,10)] (by decide)

private theorem case45node35 : ¬Holds A [0,2,3,5,9,43,44] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case45node33 hf hb hp avoid) (add_child (case45node34 hf hb hp avoid) (no_children A)))
    [(0,6),(0,0),(2,4),(3,3),(0,4),(3,7),(2,2),(5,20),(0,10),(0,2),(1,0),(2,4),(0,4),(2,2),(0,4),(3,7)] (by decide)

private theorem case45node36 : ¬Holds A [0,2,3,5,9,12,29,39,43,44] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(5,5),(9,4),(9,4),(0,6),(3,10),(2,4),(3,3),(0,4),(3,10),(2,2),(23,11),(35,5),(0,2),(9,18),(14,16),(9,4),(3,3),(5,13),(2,4),(0,2)] (by decide)

private theorem case45node37 : ¬Holds A [0,2,3,5,9,12,43,44] := by
  exact hinted_branch hf hb (hp 19 (by decide)) (add_child (case45node36 hf hb hp avoid) (no_children A))
    [(5,8),(0,10),(3,10),(2,8),(9,4),(0,13),(5,5),(9,18),(27,9),(0,6),(0,0),(2,4),(3,3),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(0,10),(9,4),(5,5),(9,4),(0,13),(3,3),(9,18),(11,17),(0,2)] (by decide)

private theorem case45node38 : ¬Holds A [0,2,3,5,12,17,18,43,44] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (no_children A)
    [(5,7),(0,6),(13,3),(2,4),(17,2),(16,2),(3,21),(2,2),(17,2),(5,13),(0,2),(12,6),(0,6),(3,3),(2,4),(3,3),(0,2)] (by decide)

private theorem case45node39 : ¬Holds A [0,2,3,5,12,18,43,44] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case45node38 hf hb hp avoid) (no_children A))
    [(3,3),(0,4),(0,10),(2,2),(12,4),(0,0),(0,2),(3,10),(0,4),(0,10),(0,2)] (by decide)

private theorem case45node40 : ¬Holds A [0,2,3,5,43,44] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case45node35 hf hb hp avoid) (add_child (case45node37 hf hb hp avoid) (add_child (case45node39 hf hb hp avoid) (no_children A))))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(2,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case45node41 : ¬Holds A [0,2,3,5,44] := by
  exact hinted_branch hf hb (hp 43 (by decide)) (add_child (case45node32 hf hb hp avoid) (add_child (case45node40 hf hb hp avoid) (no_children A)))
    [(1,0),(45,1),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(0,0),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1)] (by decide)

private theorem case45node42 : ¬Holds A [0,2,3,8,9,11,12,44] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(11,2),(8,4),(9,4),(8,2),(3,10),(0,10),(7,2),(0,4),(2,4),(2,2),(2,22),(0,13),(0,2),(8,19),(8,4),(9,4),(7,2),(2,4),(0,10),(0,2)] (by decide)

private theorem case45node43 : ¬Holds A [0,2,3,8,11,12,44] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case45node42 hf hb hp avoid) (no_children A))
    [(10,2),(0,0),(8,4),(11,2),(0,4),(2,4),(2,2),(0,13),(8,19),(0,2),(2,10),(0,0),(0,4),(2,2),(0,4),(2,4)] (by decide)

private theorem case45node44 : ¬Holds A [0,2,3,8,12,44] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case45node43 hf hb hp avoid) (no_children A))
    [(2,4),(2,2),(7,2),(0,0),(0,2),(8,3),(2,2),(0,2)] (by decide)

private theorem case45node45 : ¬Holds A [0,2,3,44] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case45node41 hf hb hp avoid) (add_child (case45node44 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case45node46 : ¬Holds A [0,44] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case45node25 hf hb hp avoid) (add_child (case45node45 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case45node47 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 44 (by decide)) (add_child (case45node46 hf hb hp avoid) (no_children A))
    [(0,0),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(128,1),(130,1),(132,1),(45,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1)] (by decide)

private theorem case45node48 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case45node47 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified45 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 45))
    (hp : ∀ x<45, Protected A x) : ∃ s∈boundaryCatalog 45, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case45node48 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 46)) (hp : ∀ x<46, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 46, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case46node0 : ¬Holds A [0,1,3,7,10,16,28,33,34,37,42,43,45] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (no_children A)
    [(3,16),(3,8),(10,7),(15,10),(10,7),(7,4),(24,10),(32,2),(26,9),(27,10),(34,5),(34,4),(0,4),(42,2),(46,1),(48,1),(50,1),(52,1),(54,1),(3,8),(0,8),(3,10),(10,7),(7,4),(0,4),(1,4),(0,2),(9,19)] (by decide)

private theorem case46node1 : ¬Holds A [0,1,7,10,16,28,33,34,37,42,43,45] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case46node0 hf hb hp avoid) (no_children A))
    [(0,2),(1,4),(1,4),(0,0)] (by decide)

private theorem case46node2 : ¬Holds A [0,1,10,28,33,34,37,42,43,45] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (add_child (case46node1 hf hb hp avoid) (no_children A))
    [(13,16),(10,3),(1,17),(1,10),(1,9),(18,6),(1,10),(20,8),(29,5),(28,4),(23,6),(0,2),(25,10),(39,4),(10,2),(9,2),(0,0),(1,5),(8,11),(1,10)] (by decide)

private theorem case46node3 : ¬Holds A [0,1,33,34,37,42,43,45] := by
  exact hinted_branch hf hb (hp 19 (by decide)) (add_child (case46node2 hf hb hp avoid) (no_children A))
    [(1,19),(21,13),(23,11),(16,10),(23,11),(29,5),(31,4),(26,9),(33,2),(0,0),(39,4),(41,2),(31,4),(32,2),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(1,17),(21,13),(1,22),(23,11),(24,10),(1,7),(26,9),(11,17),(0,0)] (by decide)

private theorem case46node4 : ¬Holds A [0,1,33,37,42,43,45] := by
  exact hinted_branch hf hb (hp 40 (by decide)) (add_child (case46node3 hf hb hp avoid) (no_children A))
    [(37,4),(41,2),(42,2),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(37,2),(36,2),(0,0),(42,2),(33,3),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1)] (by decide)

private theorem case46node5 : ¬Holds A [0,1,3,4,9,13,40,42,43,45] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (no_children A)
    [(0,10),(9,5),(4,10),(3,7),(4,6),(3,11),(0,13),(9,3),(26,9),(27,10),(38,3),(1,4),(0,4),(3,2),(46,1),(48,1),(50,1),(52,1),(54,1),(13,4),(4,6),(9,4),(4,6),(0,5),(0,4),(9,3),(0,2),(9,19)] (by decide)

private theorem case46node6 : ¬Holds A [0,1,3,4,10,15,40,42,43,45] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case46node7 : ¬Holds A [0,1,3,4,40,42,43,45] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case46node5 hf hb hp avoid) (add_child (case46node6 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case46node8 : ¬Holds A [0,1,3,7,10,12,40,42,43,45] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (no_children A)
    [(12,16),(12,15),(10,16),(24,10),(35,6),(37,4),(39,4),(40,2),(35,6),(0,19),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(12,15),(1,12),(3,10),(1,10),(7,6),(3,10),(7,4),(10,2),(0,10),(37,4),(1,3),(39,4),(10,3)] (by decide)

private theorem case46node9 : ¬Holds A [0,1,3,7,10,40,42,43,45] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (add_child (case46node8 hf hb hp avoid) (no_children A))
    [(0,0),(7,4),(0,8),(3,7),(0,9),(3,8),(0,4),(1,3),(1,4),(0,22),(0,2),(23,12),(3,22),(7,4),(0,8),(0,4),(1,4),(0,2),(0,4)] (by decide)

private theorem case46node10 : ¬Holds A [0,1,3,7,8,12,40,42,43,45] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (no_children A)
    [(7,2),(10,2),(11,2),(6,2),(1,3),(1,4),(1,8),(0,2),(7,6),(12,16),(8,3),(1,3),(6,2),(1,3)] (by decide)

private theorem case46node11 : ¬Holds A [0,1,3,8,12,40,42,43,45] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case46node10 hf hb hp avoid) (no_children A))
    [(1,3),(6,2),(7,2),(0,2),(3,6),(8,3),(4,3),(0,0)] (by decide)

private theorem case46node12 : ¬Holds A [0,1,3,40,42,43,45] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case46node7 hf hb hp avoid) (add_child (case46node9 hf hb hp avoid) (add_child (case46node11 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case46node13 : ¬Holds A [0,1,4,6,9,10,40,42,43,45] := by
  exact hinted_branch hf hb (hp 25 (by decide)) (no_children A)
    [(10,16),(10,17),(6,18),(22,10),(9,13),(30,6),(37,4),(39,4),(40,2),(4,7),(35,6),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(10,17),(6,18),(1,10),(1,9),(10,6),(1,10),(9,2),(1,9),(1,4),(4,2),(0,4),(37,4)] (by decide)

private theorem case46node14 : ¬Holds A [0,1,4,6,9,40,42,43,45] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case46node13 hf hb hp avoid) (no_children A))
    [(4,3),(1,4),(6,4),(4,2),(6,4),(0,4),(0,2),(4,19),(6,19),(1,4),(0,0),(0,2),(6,4)] (by decide)

private theorem case46node15 : ¬Holds A [0,1,4,6,40,42,43,45] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case46node14 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case46node16 : ¬Holds A [0,1,40,42,43,45] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case46node12 hf hb hp avoid) (add_child (case46node7 hf hb hp avoid) (add_child (case46node15 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case46node17 : ¬Holds A [0,1,42,43,45] := by
  exact hinted_branch hf hb (hp 41 (by decide)) (add_child (case46node4 hf hb hp avoid) (add_child (case46node16 hf hb hp avoid) (no_children A)))
    [(41,2),(1,0),(39,4),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(39,4),(39,4),(42,2),(0,0),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1)] (by decide)

private theorem case46node18 : ¬Holds A [0,1,3,4,9,13,44,45] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (no_children A)
    [(0,10),(9,5),(4,10),(3,7),(4,6),(3,11),(0,13),(9,3),(0,14),(27,10),(0,5),(1,4),(0,4),(3,2),(46,1),(48,1),(50,1),(52,1),(54,1),(13,4),(4,6),(9,4),(4,6),(0,5),(0,4),(9,3),(0,2),(9,19)] (by decide)

private theorem case46node19 : ¬Holds A [0,1,3,4,10,15,44,45] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case46node20 : ¬Holds A [0,1,3,4,44,45] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case46node18 hf hb hp avoid) (add_child (case46node19 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case46node21 : ¬Holds A [0,1,3,7,8,10,44,45] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(6,2),(1,3),(1,4),(7,2),(0,2),(3,5),(8,3),(3,2),(0,2),(7,2)] (by decide)

private theorem case46node22 : ¬Holds A [0,1,3,7,9,10,29,40,44,45] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(7,4),(10,3),(9,2),(1,10),(3,8),(7,2),(1,10),(0,4),(1,3),(1,4),(1,23),(0,2),(29,9),(7,20),(9,2),(9,2),(3,14),(1,3),(7,2),(1,10)] (by decide)

private theorem case46node23 : ¬Holds A [0,1,3,7,9,10,44,45] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (add_child (case46node22 hf hb hp avoid) (no_children A))
    [(0,10),(3,8),(10,7),(3,7),(0,8),(7,4),(0,13),(9,2),(7,20),(27,10),(7,2),(0,0),(0,4),(1,3),(46,1),(48,1),(50,1),(52,1),(54,1),(3,8),(0,8),(9,4),(0,8),(7,2),(0,4),(9,2),(0,2),(10,18)] (by decide)

private theorem case46node24 : ¬Holds A [0,1,3,7,10,44,45] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case46node21 hf hb hp avoid) (add_child (case46node23 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0),(0,4),(1,3),(1,4),(7,4),(0,2),(0,23),(3,22),(0,4),(0,4),(0,2),(1,4)] (by decide)

private theorem case46node25 : ¬Holds A [0,1,3,7,8,12,18,44,45] := by
  exact hinted_branch hf hb (hp 31 (by decide)) (no_children A)
    [(18,14),(3,16),(7,12),(8,11),(1,18),(0,19),(43,2),(12,7),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(7,12),(7,12),(8,11),(1,12),(3,10),(1,19),(7,6),(12,4),(3,6),(3,5),(7,2),(43,2),(1,3),(7,6),(46,1)] (by decide)

private theorem case46node26 : ¬Holds A [0,1,3,7,8,12,44,45] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case46node25 hf hb hp avoid) (no_children A))
    [(6,2),(1,3),(8,3),(7,2),(0,2),(3,5),(0,0),(3,2),(0,2),(7,2)] (by decide)

private theorem case46node27 : ¬Holds A [0,1,3,8,12,44,45] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case46node26 hf hb hp avoid) (no_children A))
    [(1,3),(6,2),(7,2),(0,2),(3,6),(8,3),(4,3),(0,0)] (by decide)

private theorem case46node28 : ¬Holds A [0,1,3,44,45] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case46node20 hf hb hp avoid) (add_child (case46node24 hf hb hp avoid) (add_child (case46node27 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case46node29 : ¬Holds A [0,1,4,6,9,10,15,44,45] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (no_children A)
    [(0,10),(15,3),(10,6),(9,7),(6,5),(1,23),(6,4),(9,2),(4,12),(27,10),(8,2),(1,4),(0,16),(4,2),(46,1),(48,1),(50,1),(52,1),(54,1),(15,2),(14,2),(6,4),(6,5),(8,2),(6,4),(9,2),(0,2),(10,18)] (by decide)

private theorem case46node30 : ¬Holds A [0,1,4,6,9,10,44,45] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (add_child (case46node29 hf hb hp avoid) (no_children A))
    [(6,4),(9,2),(6,5),(0,10),(8,2),(1,4),(0,10),(4,2),(0,11),(0,4),(0,2),(23,12),(4,21),(9,2),(8,2),(0,0),(8,2),(0,2),(0,10)] (by decide)

private theorem case46node31 : ¬Holds A [0,1,4,6,9,44,45] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case46node30 hf hb hp avoid) (no_children A))
    [(4,3),(1,4),(6,4),(4,2),(6,4),(0,4),(0,2),(0,23),(4,21),(1,4),(0,0),(0,2),(6,4)] (by decide)

private theorem case46node32 : ¬Holds A [0,1,4,6,44,45] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case46node31 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case46node33 : ¬Holds A [0,1,44,45] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case46node28 hf hb hp avoid) (add_child (case46node20 hf hb hp avoid) (add_child (case46node32 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case46node34 : ¬Holds A [0,1,45] := by
  exact hinted_branch hf hb (hp 44 (by decide)) (add_child (case46node17 hf hb hp avoid) (add_child (case46node33 hf hb hp avoid) (no_children A)))
    [(1,0),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(128,1),(130,1),(132,1),(0,0),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1)] (by decide)

private theorem case46node35 : ¬Holds A [0,2,3,5,33,37,42,43,45] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (no_children A)
    [(3,16),(5,15),(3,18),(15,10),(2,13),(23,6),(24,10),(32,6),(0,6),(27,10),(2,4),(3,3),(0,4),(42,2),(46,1),(48,1),(50,1),(52,1),(54,1),(5,15),(3,18),(3,10),(0,6),(2,4),(0,4),(2,2),(0,6),(9,19)] (by decide)

private theorem case46node36 : ¬Holds A [0,2,3,5,19,40,42,43,45] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (no_children A)
    [(2,20),(0,21),(3,21),(5,20),(5,13),(19,13),(3,13),(35,6),(37,4),(39,4),(40,2),(0,6),(5,15),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(0,21),(3,21),(5,20),(13,7),(3,9),(3,7),(3,3),(13,17),(5,8),(0,2)] (by decide)

private theorem case46node37 : ¬Holds A [0,2,3,5,40,42,43,45] := by
  exact hinted_branch hf hb (hp 19 (by decide)) (add_child (case46node36 hf hb hp avoid) (no_children A))
    [(0,0),(2,20),(2,20),(2,21),(3,13),(5,20),(5,21),(26,8),(35,6),(37,4),(39,4),(40,2),(3,3),(0,4),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(0,21),(2,20),(2,21),(3,21),(5,20),(3,3),(12,15),(11,17),(0,2)] (by decide)

private theorem case46node38 : ¬Holds A [0,2,3,5,42,43,45] := by
  exact hinted_branch hf hb (hp 41 (by decide)) (add_child (case46node35 hf hb hp avoid) (add_child (case46node37 hf hb hp avoid) (no_children A)))
    [(41,2),(1,0),(39,4),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(39,4),(39,4),(42,2),(0,0),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1)] (by decide)

private theorem case46node39 : ¬Holds A [0,2,3,5,9,11,12,44,45] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (no_children A)
    [(9,19),(12,17),(5,21),(0,13),(11,13),(2,11),(33,7),(2,10),(43,2),(0,10),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(12,17),(5,21),(3,10),(5,8),(12,6),(9,4),(11,2),(5,8),(0,10),(3,3),(2,8),(9,4),(0,2)] (by decide)

private theorem case46node40 : ¬Holds A [0,2,3,5,9,20,30,44,45] := by
  exact hinted_branch hf hb (hp 22 (by decide)) (no_children A)
    [(0,23),(2,22),(3,22),(20,6),(0,10),(20,13),(2,8),(3,7),(2,19),(5,5),(20,13),(2,10),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(2,22),(18,7),(20,6),(14,7),(9,19),(0,6),(2,4),(0,4),(2,2),(20,13),(2,10)] (by decide)

private theorem case46node41 : ¬Holds A [0,2,3,5,9,44,45] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case46node39 hf hb hp avoid) (add_child (case46node40 hf hb hp avoid) (no_children A)))
    [(0,6),(0,0),(2,4),(3,3),(0,4),(3,7),(2,2),(3,22),(0,10),(0,2),(1,0),(2,4),(0,4),(2,2),(0,4),(3,7)] (by decide)

private theorem case46node42 : ¬Holds A [0,2,3,5,9,12,30,31,44,45] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (no_children A)
    [(9,19),(28,2),(29,2),(0,13),(2,22),(30,2),(33,7),(9,12),(43,2),(0,10),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(26,3),(29,2),(3,10),(5,8),(30,2),(9,4),(5,5),(5,8),(0,10),(3,3),(2,8),(9,4),(0,2)] (by decide)

private theorem case46node43 : ¬Holds A [0,2,3,5,9,12,30,44,45] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (add_child (case46node42 hf hb hp avoid) (no_children A))
    [(0,10),(5,8),(12,5),(9,4),(22,5),(5,5),(0,13),(5,21),(26,5),(27,10),(2,4),(3,3),(0,4),(0,0),(46,1),(48,1),(50,1),(52,1),(54,1),(2,8),(12,3),(9,4),(10,3),(2,4),(0,4),(2,2),(0,6),(9,19)] (by decide)

private theorem case46node44 : ¬Holds A [0,2,3,5,9,12,44,45] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case46node43 hf hb hp avoid) (no_children A))
    [(9,4),(12,3),(5,5),(0,10),(5,8),(0,6),(3,10),(2,4),(3,3),(0,4),(25,11),(2,2),(9,19),(12,17),(0,2),(0,0),(12,2),(11,2),(0,10),(3,3),(0,6),(3,10),(0,2)] (by decide)

private theorem case46node45 : ¬Holds A [0,2,3,5,12,17,18,44,45] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (no_children A)
    [(5,7),(0,6),(13,3),(2,4),(17,2),(16,2),(2,22),(2,2),(17,2),(5,13),(0,2),(12,6),(0,6),(3,3),(2,4),(3,3),(0,2)] (by decide)

private theorem case46node46 : ¬Holds A [0,2,3,5,12,18,44,45] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case46node45 hf hb hp avoid) (no_children A))
    [(3,3),(0,4),(0,10),(2,2),(12,4),(0,0),(0,2),(3,10),(0,4),(0,10),(0,2)] (by decide)

private theorem case46node47 : ¬Holds A [0,2,3,5,44,45] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case46node41 hf hb hp avoid) (add_child (case46node44 hf hb hp avoid) (add_child (case46node46 hf hb hp avoid) (no_children A))))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(2,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case46node48 : ¬Holds A [0,2,3,5,45] := by
  exact hinted_branch hf hb (hp 44 (by decide)) (add_child (case46node38 hf hb hp avoid) (add_child (case46node47 hf hb hp avoid) (no_children A)))
    [(1,0),(46,1),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(128,1),(130,1),(132,1),(0,0),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1)] (by decide)

private theorem case46node49 : ¬Holds A [0,2,3,8,9,11,12,17,45] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(11,2),(8,4),(9,4),(8,2),(3,10),(11,7),(7,2),(0,4),(2,4),(2,2),(11,7),(0,13),(0,2),(8,10),(8,4),(9,4),(7,2),(2,4),(0,10),(0,2)] (by decide)

private theorem case46node50 : ¬Holds A [0,2,3,8,9,11,12,45] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case46node49 hf hb hp avoid) (no_children A))
    [(7,2),(0,4),(2,4),(2,2),(9,4),(0,0),(0,2),(8,4),(0,4),(2,4),(0,2)] (by decide)

private theorem case46node51 : ¬Holds A [0,2,3,8,11,12,17,18,45] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (no_children A)
    [(10,2),(0,10),(8,4),(11,2),(0,4),(2,4),(2,2),(12,7),(8,10),(0,2),(2,10),(0,10),(0,4),(2,2),(0,4),(2,4)] (by decide)

private theorem case46node52 : ¬Holds A [0,2,3,8,11,12,18,45] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case46node51 hf hb hp avoid) (no_children A))
    [(3,5),(0,4),(2,4),(2,2),(12,4),(0,0),(0,2),(8,4),(0,4),(2,4),(0,2)] (by decide)

private theorem case46node53 : ¬Holds A [0,2,3,8,11,12,45] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case46node50 hf hb hp avoid) (add_child (case46node52 hf hb hp avoid) (no_children A)))
    [(0,4),(3,3),(2,2),(0,0),(10,2),(0,2),(1,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case46node54 : ¬Holds A [0,2,3,8,12,45] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case46node53 hf hb hp avoid) (no_children A))
    [(2,4),(2,2),(7,2),(0,0),(0,2),(8,3),(2,2),(0,2)] (by decide)

private theorem case46node55 : ¬Holds A [0,2,3,45] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case46node48 hf hb hp avoid) (add_child (case46node54 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case46node56 : ¬Holds A [0,45] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case46node34 hf hb hp avoid) (add_child (case46node55 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case46node57 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 45 (by decide)) (add_child (case46node56 hf hb hp avoid) (no_children A))
    [(0,0),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(131,1),(133,1),(135,1),(46,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1)] (by decide)

private theorem case46node58 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case46node57 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified46 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 46))
    (hp : ∀ x<46, Protected A x) : ∃ s∈boundaryCatalog 46, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case46node58 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 47)) (hp : ∀ x<47, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 47, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case47node0 : ¬Holds A [0,1,26,34,38,43,44,46] := by
  exact hinted_branch hf hb (hp 35 (by decide)) (no_children A)
    [(26,10),(36,2),(37,2),(38,4),(34,6),(43,2),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(34,3),(31,4),(26,4),(34,6),(40,4),(23,4),(42,2),(0,20),(0,18),(43,2),(24,11),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1)] (by decide)

private theorem case47node1 : ¬Holds A [0,1,34,38,43,44,46] := by
  exact hinted_branch hf hb (hp 30 (by decide)) (add_child (case47node0 hf hb hp avoid) (no_children A))
    [(30,5),(32,7),(32,7),(34,3),(0,0),(40,4),(42,2),(0,24),(22,13),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(28,4),(26,7),(33,6),(22,13),(25,10),(34,3),(0,24),(22,13),(34,6),(40,4),(38,4),(42,2),(0,18),(0,2),(43,2)] (by decide)

private theorem case47node2 : ¬Holds A [0,1,3,4,9,13,41,43,44,46] := by
  exact hinted_branch hf hb (hp 28 (by decide)) (no_children A)
    [(13,16),(13,15),(0,14),(25,10),(36,6),(38,4),(40,4),(41,2),(36,6),(1,19),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(0,14),(0,14),(4,10),(20,13),(13,6),(4,10),(4,6),(36,6),(1,10),(38,4),(39,3),(40,4),(0,2),(41,2)] (by decide)

private theorem case47node3 : ¬Holds A [0,1,3,4,10,15,41,43,44,46] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case47node4 : ¬Holds A [0,1,3,4,41,43,44,46] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case47node2 hf hb hp avoid) (add_child (case47node3 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case47node5 : ¬Holds A [0,1,3,7,10,41,43,44,46] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (no_children A)
    [(10,18),(10,19),(7,19),(7,18),(3,21),(7,16),(39,3),(0,11),(1,10),(43,2),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(7,19),(7,19),(7,18),(1,10),(3,8),(1,21),(7,4),(3,5),(36,6),(3,8),(1,3),(39,3),(40,4)] (by decide)

private theorem case47node6 : ¬Holds A [0,1,3,8,12,41,43,44,46] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(1,8),(12,3),(3,6),(3,10),(3,9),(8,3),(3,10),(12,18),(1,12),(0,4),(1,3),(0,5),(39,3),(0,2),(12,18),(43,2),(12,2),(11,2),(0,10),(3,5),(1,3),(3,10),(3,20)] (by decide)

private theorem case47node7 : ¬Holds A [0,1,3,41,43,44,46] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case47node4 hf hb hp avoid) (add_child (case47node5 hf hb hp avoid) (add_child (case47node6 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case47node8 : ¬Holds A [0,1,4,6,9,10,41,43,44,46] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(6,5),(10,4),(6,4),(9,2),(0,10),(1,10),(8,2),(1,4),(1,22),(4,2),(24,11),(0,4),(0,2),(40,4),(41,2),(6,4),(6,4),(8,2),(0,10),(1,10),(0,2),(1,4)] (by decide)

private theorem case47node9 : ¬Holds A [0,1,4,6,9,41,43,44,46] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case47node8 hf hb hp avoid) (no_children A))
    [(4,3),(1,4),(6,4),(4,2),(6,4),(0,4),(0,2),(1,22),(4,21),(1,4),(0,0),(0,2),(6,4)] (by decide)

private theorem case47node10 : ¬Holds A [0,1,4,6,41,43,44,46] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case47node9 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case47node11 : ¬Holds A [0,1,41,43,44,46] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case47node7 hf hb hp avoid) (add_child (case47node4 hf hb hp avoid) (add_child (case47node10 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case47node12 : ¬Holds A [0,1,43,44,46] := by
  exact hinted_branch hf hb (hp 42 (by decide)) (add_child (case47node1 hf hb hp avoid) (add_child (case47node11 hf hb hp avoid) (no_children A)))
    [(42,2),(1,0),(40,4),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(40,4),(40,4),(43,2),(0,0),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1)] (by decide)

private theorem case47node13 : ¬Holds A [0,1,3,4,9,13,32,45,46] := by
  exact hinted_branch hf hb (hp 19 (by decide)) (no_children A)
    [(19,14),(0,10),(9,5),(4,10),(3,7),(4,6),(1,13),(0,14),(9,3),(28,10),(32,8),(0,5),(1,4),(0,4),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(9,5),(13,3),(4,10),(9,3),(4,6),(1,4),(3,2),(9,3),(10,19)] (by decide)

private theorem case47node14 : ¬Holds A [0,1,3,4,9,13,45,46] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (add_child (case47node13 hf hb hp avoid) (no_children A))
    [(0,10),(9,5),(4,10),(3,7),(4,6),(3,11),(0,13),(9,3),(0,14),(27,10),(0,5),(1,4),(0,4),(3,2),(0,0),(48,1),(50,1),(52,1),(54,1),(13,4),(4,6),(9,4),(4,6),(0,5),(0,4),(9,3),(0,2),(9,19)] (by decide)

private theorem case47node15 : ¬Holds A [0,1,3,4,10,15,45,46] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case47node16 : ¬Holds A [0,1,3,4,45,46] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case47node14 hf hb hp avoid) (add_child (case47node15 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case47node17 : ¬Holds A [0,1,3,7,10,12,18,45,46] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (no_children A)
    [(8,3),(0,10),(0,4),(10,2),(1,4),(7,4),(0,2),(12,4),(12,7),(0,4),(0,4),(0,2),(1,4)] (by decide)

private theorem case47node18 : ¬Holds A [0,1,3,7,10,12,45,46] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (add_child (case47node17 hf hb hp avoid) (no_children A))
    [(0,0),(7,6),(12,5),(3,10),(10,3),(7,4),(0,13),(10,2),(7,20),(27,10),(8,3),(12,18),(0,4),(44,2),(1,4),(48,1),(50,1),(52,1),(54,1),(7,6),(10,3),(3,10),(10,3),(8,3),(0,4),(10,2),(0,2),(9,19)] (by decide)

private theorem case47node19 : ¬Holds A [0,1,3,7,10,21,30,45,46] := by
  exact hinted_branch hf hb (hp 39 (by decide)) (no_children A)
    [(21,10),(30,9),(41,3),(30,7),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(30,9),(37,5),(30,4),(7,15),(44,2),(27,4),(10,12),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1)] (by decide)

private theorem case47node20 : ¬Holds A [0,1,3,7,10,45,46] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (add_child (case47node18 hf hb hp avoid) (add_child (case47node19 hf hb hp avoid) (no_children A)))
    [(0,0),(7,4),(0,8),(3,7),(0,9),(3,8),(0,4),(1,3),(1,4),(1,0),(0,2),(23,12),(3,22),(7,4),(0,8),(0,4),(1,4),(0,2),(0,4)] (by decide)

private theorem case47node21 : ¬Holds A [0,1,3,7,8,12,45,46] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (no_children A)
    [(7,2),(10,2),(11,2),(6,2),(1,3),(1,4),(1,8),(0,2),(7,6),(8,20),(8,3),(1,3),(6,2),(1,3)] (by decide)

private theorem case47node22 : ¬Holds A [0,1,3,8,12,45,46] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case47node21 hf hb hp avoid) (no_children A))
    [(1,3),(6,2),(7,2),(0,2),(3,6),(8,3),(4,3),(0,0)] (by decide)

private theorem case47node23 : ¬Holds A [0,1,3,45,46] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case47node16 hf hb hp avoid) (add_child (case47node20 hf hb hp avoid) (add_child (case47node22 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case47node24 : ¬Holds A [0,1,4,6,9,10,13,24,34,45,46] := by
  exact hinted_branch hf hb (hp 26 (by decide)) (no_children A)
    [(0,14),(1,13),(10,19),(24,6),(4,10),(6,16),(6,8),(34,7),(0,10),(44,2),(10,4),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(1,13),(22,7),(24,6),(18,7),(10,4),(6,5),(6,4),(0,10),(8,2),(10,4),(6,10),(0,2),(9,16)] (by decide)

private theorem case47node25 : ¬Holds A [0,1,4,6,9,10,13,45,46] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (add_child (case47node24 hf hb hp avoid) (no_children A))
    [(6,5),(10,4),(6,4),(9,2),(0,10),(1,10),(8,2),(1,4),(4,10),(4,2),(0,0),(0,4),(0,2),(9,19),(10,19),(6,4),(6,4),(8,2),(0,10),(1,10),(0,2),(1,4)] (by decide)

private theorem case47node26 : ¬Holds A [0,1,4,6,9,13,19,45,46] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (no_children A)
    [(4,3),(1,4),(6,4),(4,2),(6,4),(0,4),(0,2),(4,10),(13,4),(1,4),(1,10),(0,2),(6,4)] (by decide)

private theorem case47node27 : ¬Holds A [0,1,4,6,9,13,45,46] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case47node25 hf hb hp avoid) (add_child (case47node26 hf hb hp avoid) (no_children A)))
    [(1,4),(4,3),(4,2),(0,0),(9,3),(0,2),(1,0),(4,6),(4,2),(3,2),(0,0)] (by decide)

private theorem case47node28 : ¬Holds A [0,1,4,6,9,10,15,45,46] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(6,5),(10,4),(6,4),(9,2),(0,10),(1,10),(8,2),(1,4),(0,16),(4,2),(6,10),(0,4),(0,2),(9,19),(10,19),(6,4),(6,4),(8,2),(0,10),(1,10),(0,2),(1,4)] (by decide)

private theorem case47node29 : ¬Holds A [0,1,4,6,9,45,46] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case47node27 hf hb hp avoid) (add_child (case47node28 hf hb hp avoid) (no_children A)))
    [(4,2),(1,4),(0,4),(0,2),(0,0),(1,0),(0,4),(0,4)] (by decide)

private theorem case47node30 : ¬Holds A [0,1,4,6,45,46] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case47node29 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case47node31 : ¬Holds A [0,1,45,46] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case47node23 hf hb hp avoid) (add_child (case47node16 hf hb hp avoid) (add_child (case47node30 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case47node32 : ¬Holds A [0,1,46] := by
  exact hinted_branch hf hb (hp 45 (by decide)) (add_child (case47node12 hf hb hp avoid) (add_child (case47node31 hf hb hp avoid) (no_children A)))
    [(1,0),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(131,1),(133,1),(135,1),(0,0),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1)] (by decide)

private theorem case47node33 : ¬Holds A [0,2,3,5,34,38,43,44,46] := by
  exact hinted_branch hf hb (hp 17 (by decide)) (no_children A)
    [(0,18),(2,17),(0,20),(5,10),(5,9),(2,11),(3,21),(0,6),(33,6),(2,4),(3,3),(0,4),(38,4),(2,2),(43,2),(47,1),(49,1),(51,1),(2,17),(0,20),(2,10),(5,5),(3,3),(3,21),(0,6),(0,2)] (by decide)

private theorem case47node34 : ¬Holds A [0,2,3,5,9,14,41,43,44,46] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(2,8),(3,7),(0,10),(5,5),(0,13),(2,13),(0,6),(5,10),(2,4),(3,3),(0,4),(38,4),(2,2),(41,2),(14,17),(0,2),(48,1),(3,7),(0,10),(5,5),(2,4),(0,4),(2,2),(5,10),(2,4)] (by decide)

private theorem case47node35 : ¬Holds A [0,2,3,5,9,41,43,44,46] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (add_child (case47node34 hf hb hp avoid) (no_children A))
    [(0,0),(5,5),(2,8),(5,7),(0,6),(5,20),(2,4),(3,3),(0,4),(23,10),(2,2),(36,6),(38,4),(0,2),(41,2),(9,4),(0,6),(2,4),(0,4),(2,2),(2,4),(3,3)] (by decide)

private theorem case47node36 : ¬Holds A [0,2,3,5,9,12,41,43,44,46] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(5,5),(0,10),(5,8),(0,6),(3,10),(2,4),(3,3),(0,4),(9,17),(2,2),(39,3),(12,17),(0,2),(43,2),(12,2),(11,2),(0,10),(3,3),(0,6),(3,10),(0,2)] (by decide)

private theorem case47node37 : ¬Holds A [0,2,3,5,12,18,41,43,44,46] := by
  exact hinted_branch hf hb (hp 28 (by decide)) (no_children A)
    [(12,17),(12,18),(18,15),(25,10),(36,6),(38,4),(40,4),(41,2),(36,6),(5,8),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(12,18),(12,7),(2,11),(12,7),(23,11),(2,11),(3,10),(36,6),(0,6),(2,4),(39,3),(2,2),(12,4),(41,2)] (by decide)

private theorem case47node38 : ¬Holds A [0,2,3,5,41,43,44,46] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case47node35 hf hb hp avoid) (add_child (case47node36 hf hb hp avoid) (add_child (case47node37 hf hb hp avoid) (no_children A))))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(2,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case47node39 : ¬Holds A [0,2,3,5,43,44,46] := by
  exact hinted_branch hf hb (hp 42 (by decide)) (add_child (case47node33 hf hb hp avoid) (add_child (case47node38 hf hb hp avoid) (no_children A)))
    [(42,2),(1,0),(40,4),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(40,4),(40,4),(43,2),(0,0),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1)] (by decide)

private theorem case47node40 : ¬Holds A [0,2,3,5,9,17,19,20,45,46] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (no_children A)
    [(2,4),(3,3),(0,4),(11,4),(2,2),(17,2),(14,4),(0,2),(16,5),(5,2),(2,2),(5,7),(2,2)] (by decide)

private theorem case47node41 : ¬Holds A [0,2,3,5,9,45,46] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (add_child (case47node40 hf hb hp avoid) (no_children A))
    [(0,10),(0,0),(2,8),(3,7),(2,13),(5,5),(0,13),(5,21),(0,6),(27,10),(2,4),(3,3),(0,4),(44,2),(2,2),(48,1),(50,1),(52,1),(54,1),(2,8),(2,8),(9,4),(0,6),(2,4),(0,4),(2,2),(0,6),(9,19)] (by decide)

private theorem case47node42 : ¬Holds A [0,2,3,5,9,12,45,46] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(2,8),(9,4),(0,10),(5,5),(0,13),(3,10),(0,6),(0,24),(2,4),(3,3),(0,4),(9,19),(2,2),(12,18),(44,2),(0,2),(48,1),(9,4),(0,10),(5,5),(2,4),(0,4),(2,2),(0,24),(2,4)] (by decide)

private theorem case47node43 : ¬Holds A [0,2,3,5,12,18,45,46] := by
  exact hinted_branch hf hb (hp 25 (by decide)) (no_children A)
    [(5,21),(12,7),(12,18),(2,11),(3,10),(5,16),(5,8),(32,8),(3,16),(2,17),(12,4),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(12,7),(3,10),(5,8),(3,10),(12,4),(5,8),(18,15),(0,10),(3,3),(12,4),(0,19),(0,2)] (by decide)

private theorem case47node44 : ¬Holds A [0,2,3,5,45,46] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case47node41 hf hb hp avoid) (add_child (case47node42 hf hb hp avoid) (add_child (case47node43 hf hb hp avoid) (no_children A))))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(2,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case47node45 : ¬Holds A [0,2,3,5,46] := by
  exact hinted_branch hf hb (hp 45 (by decide)) (add_child (case47node39 hf hb hp avoid) (add_child (case47node44 hf hb hp avoid) (no_children A)))
    [(1,0),(47,1),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(131,1),(133,1),(135,1),(0,0),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1)] (by decide)

private theorem case47node46 : ¬Holds A [0,2,3,8,9,11,12,17,46] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(11,2),(8,4),(9,4),(8,2),(3,10),(11,7),(7,2),(0,4),(2,4),(2,2),(11,7),(24,12),(0,2),(8,10),(8,4),(9,4),(7,2),(2,4),(0,10),(0,2)] (by decide)

private theorem case47node47 : ¬Holds A [0,2,3,8,9,11,12,46] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case47node46 hf hb hp avoid) (no_children A))
    [(7,2),(0,4),(2,4),(2,2),(9,4),(0,0),(0,2),(8,4),(0,4),(2,4),(0,2)] (by decide)

private theorem case47node48 : ¬Holds A [0,2,3,8,11,12,46] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (add_child (case47node47 hf hb hp avoid) (no_children A))
    [(0,0),(10,2),(11,2),(0,4),(11,2),(2,2),(3,10),(8,5),(0,2),(8,20),(10,2),(3,3),(0,4),(0,2)] (by decide)

private theorem case47node49 : ¬Holds A [0,2,3,8,12,46] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case47node48 hf hb hp avoid) (no_children A))
    [(2,4),(2,2),(7,2),(0,0),(0,2),(8,3),(2,2),(0,2)] (by decide)

private theorem case47node50 : ¬Holds A [0,2,3,46] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case47node45 hf hb hp avoid) (add_child (case47node49 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case47node51 : ¬Holds A [0,46] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case47node32 hf hb hp avoid) (add_child (case47node50 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case47node52 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 46 (by decide)) (add_child (case47node51 hf hb hp avoid) (no_children A))
    [(0,0),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(128,1),(130,1),(132,1),(134,1),(136,1),(138,1),(47,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1)] (by decide)

private theorem case47node53 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case47node52 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified47 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 47))
    (hp : ∀ x<47, Protected A x) : ∃ s∈boundaryCatalog 47, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case47node53 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

theorem lengths_37_47 {A : ℕ → Prop} {n : ℕ} (hl : 37≤n) (hu : n≤47)
    (hf : NoThree A) (hb : Between A (some n)) (hp : ∀ x<n, Protected A x) :
    ∃ s∈boundaryCatalog n, ∀ x, A x ↔ x∈s := by
  interval_cases n
  · exact certified37 hf hb hp
  · exact certified38 hf hb hp
  · exact certified39 hf hb hp
  · exact certified40 hf hb hp
  · exact certified41 hf hb hp
  · exact certified42 hf hb hp
  · exact certified43 hf hb hp
  · exact certified44 hf hb hp
  · exact certified45 hf hb hp
  · exact certified46 hf hb hp
  · exact certified47 hf hb hp
end LTS142.Boundary
