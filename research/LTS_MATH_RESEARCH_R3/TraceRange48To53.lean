import BoundaryList

namespace LTS142.Boundary

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option Elab.async false

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 48)) (hp : ∀ x<48, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 48, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case48node0 : ¬Holds A [0,1,12,14,30,35,36,38,39,44,45,47] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (no_children A)
    [(0,8),(6,4),(1,5),(12,2),(0,16),(0,2),(12,2),(12,10),(0,7),(1,3),(10,3)] (by decide)

private theorem case48node1 : ¬Holds A [0,1,12,35,36,39,44,45,47] := by
  exact hinted_branch hf hb (hp 22 (by decide)) (add_child (case48node0 hf hb hp avoid) (no_children A))
    [(0,23),(1,12),(26,10),(28,9),(26,10),(27,10),(34,2),(1,15),(0,0),(31,5),(36,4),(33,4),(34,2),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(1,12),(12,7),(25,11),(26,10),(27,10),(28,9),(1,8),(0,7),(31,5),(0,2),(33,4)] (by decide)

private theorem case48node2 : ¬Holds A [0,1,35,39,44,45,47] := by
  exact hinted_branch hf hb (hp 24 (by decide)) (add_child (case48node1 hf hb hp avoid) (no_children A))
    [(1,24),(26,10),(26,10),(21,10),(20,13),(29,6),(1,18),(31,5),(35,6),(39,4),(34,6),(44,2),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(25,11),(26,10),(1,18),(1,20),(19,11),(1,18),(31,5),(0,9),(33,7),(34,6),(0,2),(0,0)] (by decide)

private theorem case48node3 : ¬Holds A [0,1,3,4,9,13,42,44,45,47] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(3,7),(9,5),(9,5),(0,10),(9,3),(0,11),(9,19),(0,5),(1,4),(0,4),(3,2),(37,6),(39,4),(0,2),(42,2),(13,18),(4,6),(9,3),(0,10),(7,3),(3,2),(0,22),(0,5)] (by decide)

private theorem case48node4 : ¬Holds A [0,1,3,4,10,15,42,44,45,47] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case48node5 : ¬Holds A [0,1,3,4,42,44,45,47] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case48node3 hf hb hp avoid) (add_child (case48node4 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case48node6 : ¬Holds A [0,1,3,7,10,42,44,45,47] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (no_children A)
    [(10,18),(10,17),(3,23),(24,10),(23,13),(32,6),(39,4),(41,4),(42,2),(0,19),(37,6),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(10,17),(1,23),(0,22),(1,10),(3,8),(21,13),(7,4),(3,5),(0,10),(37,6),(1,3),(39,4),(40,3)] (by decide)

private theorem case48node7 : ¬Holds A [0,1,3,8,12,42,44,45,47] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (no_children A)
    [(12,16),(12,17),(8,18),(24,10),(1,12),(32,6),(39,4),(41,4),(42,2),(0,19),(37,6),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(12,17),(1,12),(3,10),(1,12),(12,6),(1,8),(3,6),(3,9),(0,10),(7,6),(1,3),(39,4),(40,3)] (by decide)

private theorem case48node8 : ¬Holds A [0,1,3,42,44,45,47] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case48node5 hf hb hp avoid) (add_child (case48node6 hf hb hp avoid) (add_child (case48node7 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case48node9 : ¬Holds A [0,1,4,6,9,42,44,45,47] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (no_children A)
    [(9,19),(9,20),(6,20),(24,10),(23,13),(32,6),(39,4),(41,4),(42,2),(0,10),(37,6),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(6,20),(4,20),(6,19),(4,20),(1,9),(9,7),(6,8),(1,6),(0,10),(1,4),(4,2),(0,4),(40,3)] (by decide)

private theorem case48node10 : ¬Holds A [0,1,4,6,42,44,45,47] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case48node9 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case48node11 : ¬Holds A [0,1,42,44,45,47] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case48node8 hf hb hp avoid) (add_child (case48node5 hf hb hp avoid) (add_child (case48node10 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case48node12 : ¬Holds A [0,1,44,45,47] := by
  exact hinted_branch hf hb (hp 43 (by decide)) (add_child (case48node2 hf hb hp avoid) (add_child (case48node11 hf hb hp avoid) (no_children A)))
    [(43,2),(1,0),(41,4),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(41,4),(41,4),(44,2),(0,0),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1)] (by decide)

private theorem case48node13 : ¬Holds A [0,1,3,4,9,10,13,46,47] := by
  exact hinted_branch hf hb (hp 28 (by decide)) (no_children A)
    [(10,19),(13,18),(0,14),(1,13),(1,24),(3,11),(34,7),(0,22),(0,11),(1,10),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(0,14),(0,14),(4,10),(0,11),(13,6),(10,4),(4,6),(4,9),(1,10),(8,2),(0,4),(10,4),(0,2),(4,6)] (by decide)

private theorem case48node14 : ¬Holds A [0,1,3,4,9,13,46,47] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case48node13 hf hb hp avoid) (no_children A))
    [(0,0),(11,2),(12,2),(1,4),(0,4),(3,2),(4,10),(9,5),(0,2),(9,20),(13,18),(9,3),(4,3),(1,4),(0,2),(3,2)] (by decide)

private theorem case48node15 : ¬Holds A [0,1,3,4,10,15,46,47] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case48node16 : ¬Holds A [0,1,3,4,46,47] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case48node14 hf hb hp avoid) (add_child (case48node15 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case48node17 : ¬Holds A [0,1,3,7,9,10,12,46,47] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(10,3),(7,4),(0,10),(9,2),(0,11),(3,10),(7,2),(1,12),(0,4),(1,3),(1,4),(7,21),(0,2),(12,18),(45,2),(12,2),(9,2),(0,10),(9,2),(1,3),(3,10),(7,2)] (by decide)

private theorem case48node18 : ¬Holds A [0,1,3,7,10,12,46,47] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (add_child (case48node17 hf hb hp avoid) (no_children A))
    [(0,0),(10,2),(10,2),(0,4),(1,3),(10,3),(3,10),(0,2),(7,6),(7,21),(8,3),(10,2),(0,4),(1,3)] (by decide)

private theorem case48node19 : ¬Holds A [0,1,3,7,10,21,30,46,47] := by
  exact hinted_branch hf hb (hp 17 (by decide)) (no_children A)
    [(3,8),(1,10),(1,10),(0,8),(7,4),(3,10),(3,5),(1,24),(9,13),(7,15),(27,11),(0,4),(1,3),(1,4),(45,2),(0,2),(49,1),(51,1),(15,4),(7,4),(3,5),(7,4),(3,10),(1,3),(1,24),(3,23)] (by decide)

private theorem case48node20 : ¬Holds A [0,1,3,7,10,46,47] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (add_child (case48node18 hf hb hp avoid) (add_child (case48node19 hf hb hp avoid) (no_children A)))
    [(0,0),(7,4),(0,8),(3,7),(0,9),(3,8),(0,4),(1,3),(1,4),(1,0),(0,2),(0,24),(1,24),(7,4),(0,8),(0,4),(1,4),(0,2),(0,4)] (by decide)

private theorem case48node21 : ¬Holds A [0,1,3,7,8,12,46,47] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (no_children A)
    [(7,2),(10,2),(11,2),(6,2),(1,3),(1,4),(1,8),(0,2),(7,6),(8,20),(8,3),(1,3),(6,2),(1,3)] (by decide)

private theorem case48node22 : ¬Holds A [0,1,3,8,12,46,47] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case48node21 hf hb hp avoid) (no_children A))
    [(1,3),(6,2),(7,2),(0,2),(3,6),(8,3),(4,3),(0,0)] (by decide)

private theorem case48node23 : ¬Holds A [0,1,3,46,47] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case48node16 hf hb hp avoid) (add_child (case48node20 hf hb hp avoid) (add_child (case48node22 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case48node24 : ¬Holds A [0,1,4,6,9,13,15,19,46,47] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (no_children A)
    [(4,3),(1,4),(6,4),(4,2),(6,4),(0,4),(0,2),(4,10),(13,4),(1,4),(1,10),(0,2),(6,4)] (by decide)

private theorem case48node25 : ¬Holds A [0,1,4,6,9,15,46,47] := by
  exact hinted_branch hf hb (hp 17 (by decide)) (add_child (case48node24 hf hb hp avoid) (no_children A))
    [(1,9),(0,10),(9,7),(4,6),(9,7),(6,4),(1,6),(6,10),(4,22),(4,3),(1,4),(9,20),(4,2),(0,16),(45,2),(0,2),(49,1),(51,1),(0,10),(0,0),(1,6),(9,7),(1,4),(4,2),(0,4),(4,22)] (by decide)

private theorem case48node26 : ¬Holds A [0,1,4,6,9,46,47] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (add_child (case48node25 hf hb hp avoid) (no_children A))
    [(6,4),(9,3),(6,5),(0,10),(4,3),(1,4),(0,10),(4,2),(9,20),(0,4),(0,2),(0,24),(1,24),(9,2),(8,2),(0,0),(4,3),(0,2),(0,10)] (by decide)

private theorem case48node27 : ¬Holds A [0,1,4,6,46,47] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case48node26 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case48node28 : ¬Holds A [0,1,46,47] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case48node23 hf hb hp avoid) (add_child (case48node16 hf hb hp avoid) (add_child (case48node27 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case48node29 : ¬Holds A [0,1,47] := by
  exact hinted_branch hf hb (hp 46 (by decide)) (add_child (case48node12 hf hb hp avoid) (add_child (case48node28 hf hb hp avoid) (no_children A)))
    [(1,0),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(128,1),(130,1),(132,1),(134,1),(136,1),(138,1),(0,0),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1)] (by decide)

private theorem case48node30 : ¬Holds A [0,2,3,5,35,39,44,45,47] := by
  exact hinted_branch hf hb (hp 20 (by decide)) (no_children A)
    [(5,16),(3,17),(5,18),(17,10),(3,22),(25,6),(26,10),(34,6),(28,9),(29,10),(0,6),(39,4),(2,4),(44,2),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(3,17),(5,18),(5,10),(0,13),(0,6),(2,4),(0,4),(2,2),(11,19),(0,6)] (by decide)

private theorem case48node31 : ¬Holds A [0,2,3,5,9,12,36,42,44,45,47] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(5,5),(0,10),(5,8),(0,6),(3,10),(2,4),(3,3),(0,4),(25,11),(2,2),(36,4),(41,4),(0,2),(30,7),(12,2),(11,2),(0,10),(3,3),(0,6),(3,10),(0,2)] (by decide)

private theorem case48node32 : ¬Holds A [0,2,3,5,12,36,42,44,45,47] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case48node31 hf hb hp avoid) (no_children A))
    [(0,4),(3,3),(2,2),(0,0),(10,3),(0,2),(0,19),(2,2),(2,2),(0,0)] (by decide)

private theorem case48node33 : ¬Holds A [0,2,3,5,12,42,44,45,47] := by
  exact hinted_branch hf hb (hp 36 (by decide)) (add_child (case48node32 hf hb hp avoid) (no_children A))
    [(0,0),(37,6),(38,3),(39,4),(40,3),(44,2),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(37,6),(34,5),(39,4),(40,3),(41,4),(0,13),(42,2),(12,9),(12,16),(44,2),(3,12),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1)] (by decide)

private theorem case48node34 : ¬Holds A [0,2,3,5,11,13,14,42,44,45,47] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,3),(2,2),(11,2),(0,6),(0,2),(11,2),(2,2),(2,2),(9,3)] (by decide)

private theorem case48node35 : ¬Holds A [0,2,3,5,42,44,45,47] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (add_child (case48node33 hf hb hp avoid) (add_child (case48node34 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0),(0,6),(3,7),(2,4),(3,3),(0,4),(5,22),(2,2),(0,22),(22,11),(0,2),(3,22),(0,6),(2,4),(0,4),(2,2),(3,3),(0,4)] (by decide)

private theorem case48node36 : ¬Holds A [0,2,3,5,44,45,47] := by
  exact hinted_branch hf hb (hp 43 (by decide)) (add_child (case48node30 hf hb hp avoid) (add_child (case48node35 hf hb hp avoid) (no_children A)))
    [(43,2),(1,0),(41,4),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(41,4),(41,4),(44,2),(0,0),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1)] (by decide)

private theorem case48node37 : ¬Holds A [0,2,3,5,9,11,12,14,27,39,46,47] := by
  exact hinted_branch hf hb (hp 17 (by decide)) (no_children A)
    [(11,4),(12,3),(9,4),(2,10),(11,2),(2,11),(5,10),(9,2),(27,7),(2,4),(3,3),(0,4),(12,18),(2,2),(45,2),(32,8),(49,1),(51,1),(14,2),(11,2),(2,10),(11,2),(3,3),(5,10),(9,2),(0,2)] (by decide)

private theorem case48node38 : ¬Holds A [0,2,3,5,9,11,12,14,46,47] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case48node37 hf hb hp avoid) (no_children A))
    [(9,4),(12,3),(11,2),(0,10),(9,6),(9,2),(3,10),(2,4),(3,3),(0,4),(3,12),(2,2),(0,0),(0,15),(0,2),(45,2),(11,2),(11,2),(0,10),(3,3),(9,2),(3,10),(0,2)] (by decide)

private theorem case48node39 : ¬Holds A [0,2,3,5,9,14,46,47] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case48node38 hf hb hp avoid) (no_children A))
    [(0,6),(0,0),(2,4),(3,3),(0,4),(3,7),(2,2),(2,23),(0,10),(0,2),(14,17),(2,4),(0,4),(2,2),(0,4),(3,7)] (by decide)

private theorem case48node40 : ¬Holds A [0,2,3,5,9,46,47] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (add_child (case48node39 hf hb hp avoid) (no_children A))
    [(0,0),(5,5),(2,8),(5,7),(0,6),(2,23),(2,4),(3,3),(0,4),(0,24),(2,2),(25,12),(5,22),(0,2),(9,20),(9,4),(0,6),(2,4),(0,4),(2,2),(2,4),(3,3)] (by decide)

private theorem case48node41 : ¬Holds A [0,2,3,5,9,11,12,46,47] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (add_child (case48node38 hf hb hp avoid) (no_children A))
    [(11,2),(9,4),(9,4),(9,2),(5,7),(2,4),(3,3),(0,4),(3,10),(2,2),(0,24),(24,12),(0,2),(5,22),(0,0),(9,4),(9,2),(5,7),(2,4),(0,2)] (by decide)

private theorem case48node42 : ¬Holds A [0,2,3,5,9,12,46,47] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (add_child (case48node41 hf hb hp avoid) (no_children A))
    [(0,0),(5,5),(9,4),(2,4),(3,3),(0,4),(0,24),(2,2),(5,8),(12,18),(0,2),(2,11),(0,6),(3,3),(2,4),(3,3),(0,2)] (by decide)

private theorem case48node43 : ¬Holds A [0,2,3,5,12,18,46,47] := by
  exact hinted_branch hf hb (hp 25 (by decide)) (no_children A)
    [(3,23),(12,7),(12,18),(2,11),(3,10),(5,16),(5,8),(32,8),(3,16),(2,17),(45,2),(0,19),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(12,7),(3,10),(5,8),(3,10),(12,4),(5,8),(18,15),(0,10),(3,3),(12,4),(0,19),(0,2)] (by decide)

private theorem case48node44 : ¬Holds A [0,2,3,5,46,47] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case48node40 hf hb hp avoid) (add_child (case48node42 hf hb hp avoid) (add_child (case48node43 hf hb hp avoid) (no_children A))))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(2,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case48node45 : ¬Holds A [0,2,3,5,47] := by
  exact hinted_branch hf hb (hp 46 (by decide)) (add_child (case48node36 hf hb hp avoid) (add_child (case48node44 hf hb hp avoid) (no_children A)))
    [(1,0),(48,1),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(128,1),(130,1),(132,1),(134,1),(136,1),(138,1),(0,0),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1)] (by decide)

private theorem case48node46 : ¬Holds A [0,2,3,8,9,11,12,17,47] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(11,2),(8,4),(9,4),(8,2),(3,10),(11,7),(7,2),(0,4),(2,4),(2,2),(11,7),(0,13),(0,2),(8,10),(8,4),(9,4),(7,2),(2,4),(0,10),(0,2)] (by decide)

private theorem case48node47 : ¬Holds A [0,2,3,8,9,11,12,47] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case48node46 hf hb hp avoid) (no_children A))
    [(7,2),(0,4),(2,4),(2,2),(9,4),(0,0),(0,2),(8,4),(0,4),(2,4),(0,2)] (by decide)

private theorem case48node48 : ¬Holds A [0,2,3,8,11,12,17,18,47] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (no_children A)
    [(10,2),(0,10),(8,4),(11,2),(0,4),(2,4),(2,2),(12,7),(8,10),(0,2),(2,10),(0,10),(0,4),(2,2),(0,4),(2,4)] (by decide)

private theorem case48node49 : ¬Holds A [0,2,3,8,11,12,18,47] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case48node48 hf hb hp avoid) (no_children A))
    [(3,5),(0,4),(2,4),(2,2),(12,4),(0,0),(0,2),(8,4),(0,4),(2,4),(0,2)] (by decide)

private theorem case48node50 : ¬Holds A [0,2,3,8,11,12,47] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case48node47 hf hb hp avoid) (add_child (case48node49 hf hb hp avoid) (no_children A)))
    [(0,4),(3,3),(2,2),(0,0),(10,2),(0,2),(1,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case48node51 : ¬Holds A [0,2,3,8,12,47] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case48node50 hf hb hp avoid) (no_children A))
    [(2,4),(2,2),(7,2),(0,0),(0,2),(8,3),(2,2),(0,2)] (by decide)

private theorem case48node52 : ¬Holds A [0,2,3,47] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case48node45 hf hb hp avoid) (add_child (case48node51 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case48node53 : ¬Holds A [0,47] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case48node29 hf hb hp avoid) (add_child (case48node52 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case48node54 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 47 (by decide)) (add_child (case48node53 hf hb hp avoid) (no_children A))
    [(0,0),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(131,1),(133,1),(135,1),(137,1),(139,1),(141,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1),(70,1)] (by decide)

private theorem case48node55 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case48node54 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified48 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 48))
    (hp : ∀ x<48, Protected A x) : ∃ s∈boundaryCatalog 48, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case48node55 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 49)) (hp : ∀ x<49, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 49, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case49node0 : ¬Holds A [0,1,10,30,36,37,40,45,46,48] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (no_children A)
    [(0,19),(1,10),(10,7),(24,7),(22,5),(23,8),(24,7),(32,5),(34,4),(27,10),(36,2),(29,9),(42,4),(44,2),(32,5),(30,4),(50,1),(52,1),(54,1),(1,10),(0,11),(12,10),(14,9),(23,8),(0,7),(10,16),(0,2),(27,10)] (by decide)

private theorem case49node1 : ¬Holds A [0,1,7,33,36,37,40,45,46,48] := by
  exact hinted_branch hf hb (hp 19 (by decide)) (no_children A)
    [(1,19),(21,13),(21,13),(7,10),(7,9),(29,5),(1,7),(26,8),(35,2),(28,10),(33,4),(30,4),(37,4),(32,5),(45,2),(49,1),(51,1),(53,1),(55,1),(57,1),(7,14),(21,13),(1,7),(7,5),(0,8),(1,7),(26,8),(3,5),(28,10)] (by decide)

private theorem case49node2 : ¬Holds A [0,1,36,37,40,45,46,48] := by
  exact hinted_branch hf hb (hp 20 (by decide)) (add_child (case49node0 hf hb hp avoid) (add_child (case49node1 hf hb hp avoid) (no_children A)))
    [(0,21),(1,19),(24,13),(26,11),(28,10),(0,16),(32,5),(34,4),(28,10),(36,2),(0,0),(42,4),(44,2),(1,0),(34,4),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(0,19),(0,19),(1,23),(0,13),(10,16),(26,11),(27,10),(28,10),(0,2),(0,0)] (by decide)

private theorem case49node3 : ¬Holds A [0,1,36,40,45,46,48] := by
  exact hinted_branch hf hb (hp 43 (by decide)) (add_child (case49node2 hf hb hp avoid) (no_children A))
    [(40,4),(44,2),(45,2),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(40,2),(39,2),(0,0),(45,2),(36,3),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1)] (by decide)

private theorem case49node4 : ¬Holds A [0,1,3,4,9,13,43,45,46,48] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (no_children A)
    [(9,19),(0,14),(1,13),(3,22),(3,11),(4,10),(33,7),(41,3),(3,17),(0,10),(45,2),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(1,13),(3,11),(3,22),(3,11),(9,5),(3,7),(20,15),(9,3),(0,10),(1,4),(3,2),(3,7),(40,4)] (by decide)

private theorem case49node5 : ¬Holds A [0,1,3,4,10,15,43,45,46,48] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case49node6 : ¬Holds A [0,1,3,4,43,45,46,48] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case49node4 hf hb hp avoid) (add_child (case49node5 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case49node7 : ¬Holds A [0,1,3,7,10,43,45,46,48] := by
  exact hinted_branch hf hb (hp 28 (by decide)) (no_children A)
    [(10,19),(10,20),(7,20),(25,10),(24,13),(33,6),(40,4),(42,4),(43,2),(1,10),(38,6),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(7,20),(7,20),(7,19),(0,11),(23,11),(10,7),(0,8),(0,11),(1,10),(38,6),(0,4),(1,4),(0,2),(42,4)] (by decide)

private theorem case49node8 : ¬Holds A [0,1,3,8,12,43,45,46,48] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(1,8),(12,3),(3,6),(3,10),(3,9),(8,3),(3,10),(12,18),(1,12),(0,4),(1,3),(0,5),(8,20),(0,2),(12,18),(12,19),(12,2),(11,2),(0,10),(3,5),(1,3),(3,10),(1,22)] (by decide)

private theorem case49node9 : ¬Holds A [0,1,3,43,45,46,48] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case49node6 hf hb hp avoid) (add_child (case49node7 hf hb hp avoid) (add_child (case49node8 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case49node10 : ¬Holds A [0,1,4,6,9,10,43,45,46,48] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(6,5),(10,4),(6,4),(9,2),(0,10),(1,10),(8,2),(1,4),(1,22),(4,2),(0,25),(0,4),(0,2),(40,4),(42,4),(6,4),(6,4),(8,2),(0,10),(1,10),(0,2),(1,4)] (by decide)

private theorem case49node11 : ¬Holds A [0,1,4,6,9,43,45,46,48] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case49node10 hf hb hp avoid) (no_children A))
    [(4,3),(1,4),(6,4),(4,2),(6,4),(0,4),(0,2),(1,22),(0,25),(1,4),(0,0),(0,2),(6,4)] (by decide)

private theorem case49node12 : ¬Holds A [0,1,4,6,43,45,46,48] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case49node11 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case49node13 : ¬Holds A [0,1,43,45,46,48] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case49node9 hf hb hp avoid) (add_child (case49node6 hf hb hp avoid) (add_child (case49node12 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case49node14 : ¬Holds A [0,1,45,46,48] := by
  exact hinted_branch hf hb (hp 44 (by decide)) (add_child (case49node3 hf hb hp avoid) (add_child (case49node13 hf hb hp avoid) (no_children A)))
    [(44,2),(1,0),(42,4),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(128,1),(130,1),(132,1),(42,4),(42,4),(45,2),(0,0),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1)] (by decide)

private theorem case49node15 : ¬Holds A [0,1,3,4,9,10,13,47,48] := by
  exact hinted_branch hf hb (hp 19 (by decide)) (no_children A)
    [(1,10),(0,10),(9,5),(10,4),(3,7),(4,6),(1,13),(0,14),(9,2),(9,20),(10,20),(8,2),(1,4),(0,4),(3,2),(49,1),(51,1),(53,1),(55,1),(57,1),(9,5),(13,3),(10,4),(9,2),(4,6),(1,4),(3,2),(9,2),(9,20)] (by decide)

private theorem case49node16 : ¬Holds A [0,1,3,4,9,13,47,48] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case49node15 hf hb hp avoid) (no_children A))
    [(0,0),(11,2),(12,2),(1,4),(0,4),(3,2),(4,10),(9,5),(0,2),(9,20),(13,18),(9,3),(4,3),(1,4),(0,2),(3,2)] (by decide)

private theorem case49node17 : ¬Holds A [0,1,3,4,10,15,47,48] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case49node18 : ¬Holds A [0,1,3,4,47,48] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case49node16 hf hb hp avoid) (add_child (case49node17 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case49node19 : ¬Holds A [0,1,3,7,10,15,21,33,47,48] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(1,3),(1,4),(9,4),(0,2),(3,5),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case49node20 : ¬Holds A [0,1,3,7,10,15,39,47,48] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(1,3),(1,4),(9,4),(0,2),(3,5),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case49node21 : ¬Holds A [0,1,3,7,10,47,48] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (add_child (case49node19 hf hb hp avoid) (add_child (case49node20 hf hb hp avoid) (no_children A)))
    [(7,21),(10,20),(10,20),(1,24),(23,13),(7,16),(3,19),(34,8),(1,10),(0,19),(3,8),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(3,23),(10,20),(1,24),(1,10),(3,8),(0,0),(7,4),(3,5),(0,10),(3,8),(1,3),(1,0),(0,8)] (by decide)

private theorem case49node22 : ¬Holds A [0,1,3,7,8,12,47,48] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (no_children A)
    [(7,2),(10,2),(11,2),(6,2),(1,3),(1,4),(1,8),(0,2),(7,6),(7,21),(8,3),(1,3),(6,2),(1,3)] (by decide)

private theorem case49node23 : ¬Holds A [0,1,3,8,12,47,48] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case49node22 hf hb hp avoid) (no_children A))
    [(1,3),(6,2),(7,2),(0,2),(3,6),(8,3),(4,3),(0,0)] (by decide)

private theorem case49node24 : ¬Holds A [0,1,3,47,48] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case49node18 hf hb hp avoid) (add_child (case49node21 hf hb hp avoid) (add_child (case49node23 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case49node25 : ¬Holds A [0,1,4,6,9,13,47,48] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (no_children A)
    [(0,10),(9,5),(6,8),(9,7),(4,6),(9,20),(6,4),(9,3),(0,14),(6,22),(4,3),(1,4),(13,18),(4,2),(46,2),(0,4),(50,1),(52,1),(54,1),(13,4),(4,6),(6,4),(6,5),(4,3),(6,4),(9,3),(0,2),(6,22)] (by decide)

private theorem case49node26 : ¬Holds A [0,1,4,6,9,10,15,47,48] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(6,5),(10,4),(6,4),(9,2),(0,10),(1,10),(8,2),(1,4),(0,16),(4,2),(6,10),(0,4),(0,2),(6,22),(9,20),(6,4),(6,4),(8,2),(0,10),(1,10),(0,2),(1,4)] (by decide)

private theorem case49node27 : ¬Holds A [0,1,4,6,9,47,48] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case49node25 hf hb hp avoid) (add_child (case49node26 hf hb hp avoid) (no_children A)))
    [(4,2),(1,4),(0,4),(0,2),(0,0),(1,0),(0,4),(0,4)] (by decide)

private theorem case49node28 : ¬Holds A [0,1,4,6,47,48] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case49node27 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case49node29 : ¬Holds A [0,1,47,48] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case49node24 hf hb hp avoid) (add_child (case49node18 hf hb hp avoid) (add_child (case49node28 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case49node30 : ¬Holds A [0,1,48] := by
  exact hinted_branch hf hb (hp 47 (by decide)) (add_child (case49node14 hf hb hp avoid) (add_child (case49node29 hf hb hp avoid) (no_children A)))
    [(1,0),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(131,1),(133,1),(135,1),(137,1),(139,1),(141,1),(0,0),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1),(70,1)] (by decide)

private theorem case49node31 : ¬Holds A [0,2,3,5,33,36,40,45,46,48] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (no_children A)
    [(27,10),(26,8),(29,3),(30,4),(31,3),(32,5),(33,4),(36,6),(40,4),(3,16),(45,2),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(26,8),(25,5),(30,4),(5,15),(32,5),(21,13),(34,7),(35,6),(0,10),(3,3),(36,3),(33,4),(0,2)] (by decide)

private theorem case49node32 : ¬Holds A [0,2,3,5,36,40,45,46,48] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (add_child (case49node31 hf hb hp avoid) (no_children A))
    [(0,19),(2,18),(0,21),(24,13),(26,11),(3,11),(24,7),(32,5),(0,6),(27,10),(36,3),(3,3),(0,4),(44,2),(2,2),(0,0),(50,1),(52,1),(54,1),(2,18),(0,21),(3,10),(0,6),(2,4),(0,4),(2,2),(0,6),(27,10)] (by decide)

private theorem case49node33 : ¬Holds A [0,2,3,5,9,14,43,45,46,48] := by
  exact hinted_branch hf hb (hp 30 (by decide)) (no_children A)
    [(14,17),(14,18),(0,15),(27,10),(38,6),(40,4),(42,4),(43,2),(38,6),(3,19),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(0,15),(2,13),(9,19),(2,13),(25,11),(0,10),(2,8),(38,6),(3,10),(40,4),(41,3),(0,4),(2,2),(43,2),(3,7)] (by decide)

private theorem case49node34 : ¬Holds A [0,2,3,5,9,43,45,46,48] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (add_child (case49node33 hf hb hp avoid) (no_children A))
    [(0,0),(5,5),(2,8),(5,7),(0,6),(5,20),(2,4),(3,3),(0,4),(3,21),(2,2),(5,21),(38,6),(0,2),(42,4),(9,4),(0,6),(2,4),(0,4),(2,2),(2,4),(3,3)] (by decide)

private theorem case49node35 : ¬Holds A [0,2,3,5,9,12,43,45,46,48] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(5,5),(0,10),(5,8),(0,6),(3,10),(2,4),(3,3),(0,4),(25,11),(2,2),(9,19),(41,3),(0,2),(12,19),(12,2),(11,2),(0,10),(3,3),(0,6),(3,10),(0,2)] (by decide)

private theorem case49node36 : ¬Holds A [0,2,3,5,12,18,43,45,46,48] := by
  exact hinted_branch hf hb (hp 25 (by decide)) (no_children A)
    [(5,21),(12,7),(12,18),(2,11),(3,10),(5,16),(31,7),(32,8),(41,3),(2,17),(12,4),(45,2),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(12,7),(3,10),(5,8),(3,10),(12,4),(5,8),(18,15),(0,10),(3,3),(12,4),(0,19),(0,2)] (by decide)

private theorem case49node37 : ¬Holds A [0,2,3,5,43,45,46,48] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case49node34 hf hb hp avoid) (add_child (case49node35 hf hb hp avoid) (add_child (case49node36 hf hb hp avoid) (no_children A))))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(2,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case49node38 : ¬Holds A [0,2,3,5,45,46,48] := by
  exact hinted_branch hf hb (hp 44 (by decide)) (add_child (case49node32 hf hb hp avoid) (add_child (case49node37 hf hb hp avoid) (no_children A)))
    [(44,2),(1,0),(42,4),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(128,1),(130,1),(132,1),(42,4),(42,4),(45,2),(0,0),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1)] (by decide)

private theorem case49node39 : ¬Holds A [0,2,3,5,9,11,12,27,39,47,48] := by
  exact hinted_branch hf hb (hp 20 (by decide)) (no_children A)
    [(2,10),(5,8),(12,7),(5,7),(2,8),(9,4),(2,13),(11,2),(9,20),(29,10),(9,2),(31,9),(2,4),(46,2),(0,4),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(5,8),(2,8),(11,4),(2,8),(9,2),(2,4),(11,2),(2,2),(11,19),(9,2)] (by decide)

private theorem case49node40 : ¬Holds A [0,2,3,5,9,11,12,47,48] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case49node39 hf hb hp avoid) (no_children A))
    [(9,4),(12,3),(11,2),(0,10),(5,8),(9,2),(3,10),(2,4),(3,3),(0,4),(3,23),(2,2),(0,0),(9,20),(0,2),(12,19),(11,2),(11,2),(0,10),(3,3),(9,2),(3,10),(0,2)] (by decide)

private theorem case49node41 : ¬Holds A [0,2,3,5,9,14,20,30,47,48] := by
  exact hinted_branch hf hb (hp 22 (by decide)) (no_children A)
    [(14,9),(5,10),(14,7),(9,6),(14,7),(14,4),(2,8),(3,7),(2,19),(5,5),(12,19),(2,10),(46,2),(5,16),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(5,10),(18,7),(9,6),(14,7),(14,4),(0,6),(2,4),(0,4),(2,2),(12,19),(2,10)] (by decide)

private theorem case49node42 : ¬Holds A [0,2,3,5,9,20,30,47,48] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case49node41 hf hb hp avoid) (no_children A))
    [(2,4),(3,3),(0,4),(2,10),(2,2),(5,5),(0,0),(0,2),(16,5),(5,2),(2,2),(2,10),(2,2)] (by decide)

private theorem case49node43 : ¬Holds A [0,2,3,5,9,47,48] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case49node40 hf hb hp avoid) (add_child (case49node42 hf hb hp avoid) (no_children A)))
    [(0,6),(0,0),(2,4),(3,3),(0,4),(3,7),(2,2),(0,25),(0,10),(0,2),(1,0),(2,4),(0,4),(2,2),(0,4),(3,7)] (by decide)

private theorem case49node44 : ¬Holds A [0,2,3,5,9,12,47,48] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case49node40 hf hb hp avoid) (no_children A))
    [(0,6),(0,0),(2,4),(3,3),(0,4),(9,4),(2,2),(0,13),(0,10),(0,2),(12,19),(2,4),(0,4),(2,2),(0,4),(9,4)] (by decide)

private theorem case49node45 : ¬Holds A [0,2,3,5,12,18,47,48] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (no_children A)
    [(0,6),(0,10),(2,4),(3,3),(0,4),(12,4),(2,2),(12,7),(5,22),(0,2),(12,19),(2,4),(0,4),(2,2),(0,4),(12,4)] (by decide)

private theorem case49node46 : ¬Holds A [0,2,3,5,47,48] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case49node43 hf hb hp avoid) (add_child (case49node44 hf hb hp avoid) (add_child (case49node45 hf hb hp avoid) (no_children A))))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(2,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case49node47 : ¬Holds A [0,2,3,5,48] := by
  exact hinted_branch hf hb (hp 47 (by decide)) (add_child (case49node38 hf hb hp avoid) (add_child (case49node46 hf hb hp avoid) (no_children A)))
    [(1,0),(49,1),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(131,1),(133,1),(135,1),(137,1),(139,1),(141,1),(0,0),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1),(70,1)] (by decide)

private theorem case49node48 : ¬Holds A [0,2,3,8,9,11,12,17,48] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(11,2),(8,4),(9,4),(8,2),(3,10),(11,7),(7,2),(0,4),(2,4),(2,2),(11,7),(0,13),(0,2),(8,10),(8,4),(9,4),(7,2),(2,4),(0,10),(0,2)] (by decide)

private theorem case49node49 : ¬Holds A [0,2,3,8,9,11,12,48] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case49node48 hf hb hp avoid) (no_children A))
    [(7,2),(0,4),(2,4),(2,2),(9,4),(0,0),(0,2),(8,4),(0,4),(2,4),(0,2)] (by decide)

private theorem case49node50 : ¬Holds A [0,2,3,8,11,12,18,48] := by
  exact hinted_branch hf hb (hp 24 (by decide)) (no_children A)
    [(12,7),(11,8),(18,5),(3,10),(12,9),(3,9),(0,19),(3,15),(8,5),(12,4),(8,4),(11,2),(0,19),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(11,8),(18,3),(3,10),(16,3),(8,4),(12,19),(10,2),(8,5),(0,4),(2,2),(11,2),(0,19)] (by decide)

private theorem case49node51 : ¬Holds A [0,2,3,8,11,12,48] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case49node49 hf hb hp avoid) (add_child (case49node50 hf hb hp avoid) (no_children A)))
    [(0,4),(3,3),(2,2),(0,0),(10,2),(0,2),(1,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case49node52 : ¬Holds A [0,2,3,8,12,48] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case49node51 hf hb hp avoid) (no_children A))
    [(2,4),(2,2),(7,2),(0,0),(0,2),(8,3),(2,2),(0,2)] (by decide)

private theorem case49node53 : ¬Holds A [0,2,3,48] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case49node47 hf hb hp avoid) (add_child (case49node52 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case49node54 : ¬Holds A [0,48] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case49node30 hf hb hp avoid) (add_child (case49node53 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case49node55 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 48 (by decide)) (add_child (case49node54 hf hb hp avoid) (no_children A))
    [(0,0),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(128,1),(130,1),(132,1),(134,1),(136,1),(138,1),(140,1),(142,1),(144,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1),(70,1),(71,1),(72,1)] (by decide)

private theorem case49node56 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case49node55 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified49 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 49))
    (hp : ∀ x<49, Protected A x) : ∃ s∈boundaryCatalog 49, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case49node56 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 50)) (hp : ∀ x<50, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 50, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case50node0 : ¬Holds A [0,1,37,38,40,41,46,47,49] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (no_children A)
    [(1,21),(0,21),(25,13),(27,11),(29,10),(31,10),(33,5),(35,4),(29,10),(37,2),(31,10),(37,4),(45,2),(34,4),(35,4),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(1,19),(1,19),(1,24),(1,13),(11,16),(27,11),(0,8),(29,10),(30,9),(31,10)] (by decide)

private theorem case50node1 : ¬Holds A [0,1,37,41,46,47,49] := by
  exact hinted_branch hf hb (hp 39 (by decide)) (add_child (case50node0 hf hb hp avoid) (no_children A))
    [(37,3),(0,0),(43,4),(45,2),(43,4),(41,4),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(0,0),(35,7),(33,5),(43,4),(41,4),(45,2),(25,13),(0,24),(46,2),(1,19),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1)] (by decide)

private theorem case50node2 : ¬Holds A [0,1,3,4,9,10,13,44,46,47,49] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(4,6),(10,4),(10,4),(9,2),(0,10),(1,10),(8,2),(1,4),(0,4),(3,2),(24,11),(25,12),(0,2),(10,18),(42,3),(9,4),(10,4),(8,2),(0,4),(1,10),(0,2),(1,4)] (by decide)

private theorem case50node3 : ¬Holds A [0,1,3,4,9,13,44,46,47,49] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case50node2 hf hb hp avoid) (no_children A))
    [(0,0),(11,2),(12,2),(1,4),(0,4),(3,2),(4,10),(9,5),(0,2),(9,20),(13,18),(9,3),(4,3),(1,4),(0,2),(3,2)] (by decide)

private theorem case50node4 : ¬Holds A [0,1,3,4,10,15,44,46,47,49] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case50node5 : ¬Holds A [0,1,3,4,44,46,47,49] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case50node3 hf hb hp avoid) (add_child (case50node4 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case50node6 : ¬Holds A [0,1,3,7,10,44,46,47,49] := by
  exact hinted_branch hf hb (hp 19 (by decide)) (no_children A)
    [(1,10),(0,11),(3,8),(10,7),(7,9),(0,8),(7,4),(3,24),(3,5),(28,10),(39,6),(41,4),(43,4),(44,2),(1,3),(1,4),(51,1),(53,1),(55,1),(57,1),(3,8),(3,8),(7,4),(3,5),(0,8),(7,4),(1,3),(3,5),(10,19)] (by decide)

private theorem case50node7 : ¬Holds A [0,1,3,8,12,44,46,47,49] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(1,8),(12,3),(3,6),(3,10),(3,9),(8,3),(3,10),(12,18),(1,12),(0,4),(1,3),(0,5),(39,6),(0,2),(43,4),(44,2),(12,2),(11,2),(0,10),(3,5),(1,3),(3,10),(0,23)] (by decide)

private theorem case50node8 : ¬Holds A [0,1,3,44,46,47,49] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case50node5 hf hb hp avoid) (add_child (case50node6 hf hb hp avoid) (add_child (case50node7 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case50node9 : ¬Holds A [0,1,4,6,9,10,44,46,47,49] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(6,5),(10,4),(6,4),(9,2),(0,10),(1,10),(8,2),(1,4),(0,23),(4,2),(24,11),(0,4),(0,2),(10,18),(42,3),(6,4),(6,4),(8,2),(0,10),(1,10),(0,2),(1,4)] (by decide)

private theorem case50node10 : ¬Holds A [0,1,4,6,9,44,46,47,49] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case50node9 hf hb hp avoid) (no_children A))
    [(4,3),(1,4),(6,4),(4,2),(6,4),(0,4),(0,2),(0,23),(4,21),(1,4),(0,0),(0,2),(6,4)] (by decide)

private theorem case50node11 : ¬Holds A [0,1,4,6,44,46,47,49] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case50node10 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case50node12 : ¬Holds A [0,1,44,46,47,49] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case50node8 hf hb hp avoid) (add_child (case50node5 hf hb hp avoid) (add_child (case50node11 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case50node13 : ¬Holds A [0,1,46,47,49] := by
  exact hinted_branch hf hb (hp 45 (by decide)) (add_child (case50node1 hf hb hp avoid) (add_child (case50node12 hf hb hp avoid) (no_children A)))
    [(45,2),(1,0),(43,4),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(131,1),(133,1),(135,1),(43,4),(43,4),(46,2),(0,0),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1)] (by decide)

private theorem case50node14 : ¬Holds A [0,1,3,4,9,10,12,13,48,49] := by
  exact hinted_branch hf hb (hp 29 (by decide)) (no_children A)
    [(10,20),(12,19),(13,19),(0,14),(1,13),(0,13),(3,11),(4,10),(3,10),(47,2),(1,10),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(12,19),(1,13),(3,11),(3,10),(1,10),(9,5),(9,4),(3,10),(9,2),(1,10),(1,4),(3,2),(10,4),(9,4)] (by decide)

private theorem case50node15 : ¬Holds A [0,1,3,4,9,10,13,48,49] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case50node14 hf hb hp avoid) (no_children A))
    [(8,2),(1,4),(0,4),(3,2),(10,4),(0,10),(0,2),(3,7),(10,4),(0,4),(0,4),(0,2),(0,0)] (by decide)

private theorem case50node16 : ¬Holds A [0,1,3,4,9,13,19,48,49] := by
  exact hinted_branch hf hb (hp 25 (by decide)) (no_children A)
    [(13,7),(0,14),(19,5),(4,10),(13,9),(3,17),(1,19),(0,10),(9,5),(13,4),(3,7),(47,2),(1,19),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(3,11),(19,3),(4,10),(17,3),(3,7),(13,19),(9,3),(9,5),(1,4),(3,2),(4,6),(1,19)] (by decide)

private theorem case50node17 : ¬Holds A [0,1,3,4,9,13,48,49] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case50node15 hf hb hp avoid) (add_child (case50node16 hf hb hp avoid) (no_children A)))
    [(1,4),(4,3),(3,2),(0,0),(9,3),(0,2),(1,0),(4,6),(3,2),(3,2),(0,0)] (by decide)

private theorem case50node18 : ¬Holds A [0,1,3,4,10,15,48,49] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case50node19 : ¬Holds A [0,1,3,4,48,49] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case50node17 hf hb hp avoid) (add_child (case50node18 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case50node20 : ¬Holds A [0,1,3,7,8,10,30,41,48,49] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(6,2),(1,3),(1,4),(7,2),(0,2),(3,5),(8,3),(3,2),(0,2),(7,2)] (by decide)

private theorem case50node21 : ¬Holds A [0,1,3,7,10,31,43,48,49] := by
  exact hinted_branch hf hb (hp 28 (by decide)) (no_children A)
    [(7,22),(29,2),(30,2),(25,10),(24,13),(33,6),(22,10),(35,8),(0,11),(43,4),(38,6),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(27,3),(3,24),(7,19),(0,11),(23,11),(10,7),(0,8),(0,11),(31,7),(38,6),(0,4),(1,4),(0,2),(0,8)] (by decide)

private theorem case50node22 : ¬Holds A [0,1,3,7,10,48,49] := by
  exact hinted_branch hf hb (hp 19 (by decide)) (add_child (case50node20 hf hb hp avoid) (add_child (case50node21 hf hb hp avoid) (no_children A)))
    [(1,10),(0,11),(3,8),(10,7),(7,9),(0,8),(7,4),(3,24),(3,5),(7,22),(29,11),(0,0),(1,0),(0,4),(47,2),(1,4),(51,1),(53,1),(55,1),(57,1),(3,8),(3,8),(7,4),(3,5),(0,8),(7,4),(1,3),(3,5),(7,22)] (by decide)

private theorem case50node23 : ¬Holds A [0,1,3,7,8,12,48,49] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (no_children A)
    [(8,3),(7,2),(0,8),(8,5),(6,2),(1,3),(1,4),(7,6),(0,2),(8,21),(12,19),(7,2),(6,2),(1,4),(0,2),(1,3)] (by decide)

private theorem case50node24 : ¬Holds A [0,1,3,8,12,48,49] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case50node23 hf hb hp avoid) (no_children A))
    [(1,3),(6,2),(7,2),(0,2),(3,6),(8,3),(4,3),(0,0)] (by decide)

private theorem case50node25 : ¬Holds A [0,1,3,48,49] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case50node19 hf hb hp avoid) (add_child (case50node22 hf hb hp avoid) (add_child (case50node24 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case50node26 : ¬Holds A [0,1,4,6,9,10,13,48,49] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (no_children A)
    [(6,22),(0,14),(1,13),(0,25),(13,19),(4,10),(9,13),(6,8),(1,10),(0,10),(47,2),(10,4),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(1,13),(1,13),(0,25),(1,10),(9,5),(9,7),(6,8),(9,2),(0,10),(1,4),(4,2),(0,4),(6,5)] (by decide)

private theorem case50node27 : ¬Holds A [0,1,4,6,9,13,48,49] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case50node26 hf hb hp avoid) (no_children A))
    [(4,3),(1,4),(6,4),(4,2),(6,4),(0,4),(0,2),(4,10),(0,25),(1,4),(0,0),(0,2),(6,4)] (by decide)

private theorem case50node28 : ¬Holds A [0,1,4,6,9,10,15,48,49] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (no_children A)
    [(6,22),(4,12),(1,15),(6,10),(15,9),(15,18),(9,7),(10,6),(1,10),(0,10),(47,2),(4,7),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(4,12),(1,15),(9,7),(15,5),(1,9),(9,7),(10,6),(9,2),(0,10),(1,4),(4,2),(0,4),(6,5)] (by decide)

private theorem case50node29 : ¬Holds A [0,1,4,6,9,48,49] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case50node27 hf hb hp avoid) (add_child (case50node28 hf hb hp avoid) (no_children A)))
    [(4,2),(1,4),(0,4),(0,2),(0,0),(1,0),(0,4),(0,4)] (by decide)

private theorem case50node30 : ¬Holds A [0,1,4,6,48,49] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case50node29 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case50node31 : ¬Holds A [0,1,48,49] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case50node25 hf hb hp avoid) (add_child (case50node19 hf hb hp avoid) (add_child (case50node30 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case50node32 : ¬Holds A [0,1,49] := by
  exact hinted_branch hf hb (hp 48 (by decide)) (add_child (case50node13 hf hb hp avoid) (add_child (case50node31 hf hb hp avoid) (no_children A)))
    [(1,0),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(128,1),(130,1),(132,1),(134,1),(136,1),(138,1),(140,1),(142,1),(144,1),(0,0),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1),(70,1),(71,1),(72,1)] (by decide)

private theorem case50node33 : ¬Holds A [0,2,3,5,37,41,46,47,49] := by
  exact hinted_branch hf hb (hp 20 (by decide)) (no_children A)
    [(3,18),(5,17),(3,20),(5,19),(28,10),(5,11),(2,13),(27,8),(36,6),(29,10),(0,6),(37,6),(2,4),(3,3),(46,2),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(5,17),(3,20),(5,10),(0,13),(0,6),(2,4),(0,4),(2,2),(11,19),(0,6)] (by decide)

private theorem case50node34 : ¬Holds A [0,2,3,5,11,44,46,47,49] := by
  exact hinted_branch hf hb (hp 20 (by decide)) (no_children A)
    [(2,10),(3,9),(0,12),(5,7),(2,23),(5,11),(2,13),(5,23),(28,9),(29,10),(0,6),(42,3),(2,4),(3,3),(46,2),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(3,9),(0,12),(11,4),(0,13),(0,6),(2,4),(0,4),(2,2),(11,19),(0,6)] (by decide)

private theorem case50node35 : ¬Holds A [0,2,3,5,20,29,44,46,47,49] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,3),(2,2),(12,18),(0,6),(0,2),(12,18),(2,2),(2,2),(9,21)] (by decide)

private theorem case50node36 : ¬Holds A [0,2,3,5,44,46,47,49] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (add_child (case50node34 hf hb hp avoid) (add_child (case50node35 hf hb hp avoid) (no_children A)))
    [(0,0),(0,6),(5,5),(2,4),(3,3),(0,4),(2,22),(2,2),(5,23),(1,0),(0,2),(22,12),(0,6),(3,3),(2,4),(3,3),(0,2)] (by decide)

private theorem case50node37 : ¬Holds A [0,2,3,5,46,47,49] := by
  exact hinted_branch hf hb (hp 45 (by decide)) (add_child (case50node33 hf hb hp avoid) (add_child (case50node36 hf hb hp avoid) (no_children A)))
    [(45,2),(1,0),(43,4),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(131,1),(133,1),(135,1),(43,4),(43,4),(46,2),(0,0),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1)] (by decide)

private theorem case50node38 : ¬Holds A [0,2,3,5,9,11,12,48,49] := by
  exact hinted_branch hf hb (hp 19 (by decide)) (no_children A)
    [(5,8),(0,10),(5,7),(2,8),(9,4),(0,13),(11,2),(3,24),(5,23),(9,2),(29,11),(2,4),(3,3),(0,4),(47,2),(2,2),(51,1),(53,1),(55,1),(57,1),(5,7),(9,4),(11,2),(9,4),(0,13),(11,2),(3,24),(5,23),(0,2)] (by decide)

private theorem case50node39 : ¬Holds A [0,2,3,5,9,20,30,48,49] := by
  exact hinted_branch hf hb (hp 24 (by decide)) (no_children A)
    [(0,25),(20,4),(26,3),(5,23),(28,3),(9,11),(0,10),(9,12),(2,8),(3,7),(20,15),(5,5),(12,19),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(20,6),(22,5),(0,10),(2,8),(9,6),(0,10),(0,6),(2,4),(0,4),(2,2),(5,5),(12,19)] (by decide)

private theorem case50node40 : ¬Holds A [0,2,3,5,9,48,49] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case50node38 hf hb hp avoid) (add_child (case50node39 hf hb hp avoid) (no_children A)))
    [(0,6),(0,0),(2,4),(3,3),(0,4),(3,7),(2,2),(0,25),(0,10),(0,2),(1,0),(2,4),(0,4),(2,2),(0,4),(3,7)] (by decide)

private theorem case50node41 : ¬Holds A [0,2,3,5,9,12,48,49] := by
  exact hinted_branch hf hb (hp 19 (by decide)) (no_children A)
    [(5,8),(0,10),(3,10),(2,8),(9,4),(0,13),(5,5),(3,24),(5,23),(0,6),(29,11),(2,4),(3,3),(0,4),(47,2),(2,2),(51,1),(53,1),(55,1),(57,1),(0,10),(9,4),(5,5),(9,4),(0,13),(3,3),(3,24),(5,23),(0,2)] (by decide)

private theorem case50node42 : ¬Holds A [0,2,3,5,12,18,48,49] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (no_children A)
    [(0,6),(0,10),(2,4),(3,3),(0,4),(12,4),(2,2),(12,7),(3,24),(0,2),(12,19),(2,4),(0,4),(2,2),(0,4),(12,4)] (by decide)

private theorem case50node43 : ¬Holds A [0,2,3,5,48,49] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case50node40 hf hb hp avoid) (add_child (case50node41 hf hb hp avoid) (add_child (case50node42 hf hb hp avoid) (no_children A))))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(2,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case50node44 : ¬Holds A [0,2,3,5,49] := by
  exact hinted_branch hf hb (hp 48 (by decide)) (add_child (case50node37 hf hb hp avoid) (add_child (case50node43 hf hb hp avoid) (no_children A)))
    [(1,0),(50,1),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(128,1),(130,1),(132,1),(134,1),(136,1),(138,1),(140,1),(142,1),(144,1),(0,0),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1),(70,1),(71,1),(72,1)] (by decide)

private theorem case50node45 : ¬Holds A [0,2,3,8,9,11,12,17,49] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(11,2),(8,4),(9,4),(8,2),(3,10),(11,7),(7,2),(0,4),(2,4),(2,2),(11,7),(0,13),(0,2),(8,10),(8,4),(9,4),(7,2),(2,4),(0,10),(0,2)] (by decide)

private theorem case50node46 : ¬Holds A [0,2,3,8,9,11,12,49] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case50node45 hf hb hp avoid) (no_children A))
    [(7,2),(0,4),(2,4),(2,2),(9,4),(0,0),(0,2),(8,4),(0,4),(2,4),(0,2)] (by decide)

private theorem case50node47 : ¬Holds A [0,2,3,8,11,12,49] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case50node46 hf hb hp avoid) (no_children A))
    [(10,2),(0,0),(8,4),(11,2),(0,4),(2,4),(2,2),(0,13),(3,24),(0,2),(2,10),(0,0),(0,4),(2,2),(0,4),(2,4)] (by decide)

private theorem case50node48 : ¬Holds A [0,2,3,8,12,49] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case50node47 hf hb hp avoid) (no_children A))
    [(2,4),(2,2),(7,2),(0,0),(0,2),(8,3),(2,2),(0,2)] (by decide)

private theorem case50node49 : ¬Holds A [0,2,3,49] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case50node44 hf hb hp avoid) (add_child (case50node48 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case50node50 : ¬Holds A [0,49] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case50node32 hf hb hp avoid) (add_child (case50node49 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case50node51 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 49 (by decide)) (add_child (case50node50 hf hb hp avoid) (no_children A))
    [(0,0),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(131,1),(133,1),(135,1),(137,1),(139,1),(141,1),(143,1),(145,1),(147,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1),(70,1),(71,1),(72,1),(73,1)] (by decide)

private theorem case50node52 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case50node51 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified50 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 50))
    (hp : ∀ x<50, Protected A x) : ∃ s∈boundaryCatalog 50, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case50node52 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 51)) (hp : ∀ x<51, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 51, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case51node0 : ¬Holds A [0,1,38,39,42,47,48,50] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (no_children A)
    [(0,22),(1,20),(0,20),(1,24),(29,10),(31,9),(27,7),(28,8),(37,2),(30,10),(31,9),(39,5),(39,4),(34,5),(47,2),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(0,20),(0,20),(1,24),(1,13),(26,13),(15,13),(0,8),(29,10),(30,10),(31,9)] (by decide)

private theorem case51node1 : ¬Holds A [0,1,38,42,47,48,50] := by
  exact hinted_branch hf hb (hp 45 (by decide)) (add_child (case51node0 hf hb hp avoid) (no_children A))
    [(42,4),(46,2),(47,2),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(131,1),(133,1),(135,1),(42,2),(41,2),(0,0),(47,2),(38,3),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1)] (by decide)

private theorem case51node2 : ¬Holds A [0,1,3,4,9,13,45,47,48,50] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (no_children A)
    [(9,19),(0,14),(1,13),(13,18),(3,11),(4,10),(33,7),(34,8),(43,3),(0,10),(9,5),(47,2),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(1,13),(3,11),(13,18),(3,11),(9,5),(3,7),(20,15),(9,3),(0,10),(1,4),(3,2),(3,7),(4,6)] (by decide)

private theorem case51node3 : ¬Holds A [0,1,3,4,10,15,45,47,48,50] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case51node4 : ¬Holds A [0,1,3,4,45,47,48,50] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case51node2 hf hb hp avoid) (add_child (case51node3 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case51node5 : ¬Holds A [0,1,3,7,10,12,45,47,48,50] := by
  exact hinted_branch hf hb (hp 29 (by decide)) (no_children A)
    [(10,20),(12,19),(12,20),(7,20),(3,23),(0,13),(35,7),(43,3),(3,10),(0,11),(47,2),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(12,19),(12,20),(1,12),(3,10),(1,10),(7,6),(22,15),(7,4),(10,2),(1,10),(40,6),(1,3),(42,4),(43,3)] (by decide)

private theorem case51node6 : ¬Holds A [0,1,3,7,10,45,47,48,50] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (add_child (case51node5 hf hb hp avoid) (no_children A))
    [(0,0),(7,4),(0,8),(3,7),(0,9),(3,8),(0,4),(1,3),(1,4),(10,21),(0,2),(23,12),(24,13),(7,4),(0,8),(0,4),(1,4),(0,2),(0,4)] (by decide)

private theorem case51node7 : ¬Holds A [0,1,3,7,8,12,45,47,48,50] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (no_children A)
    [(7,2),(10,2),(11,2),(6,2),(1,3),(1,4),(1,8),(0,2),(7,6),(7,21),(8,3),(1,3),(6,2),(1,3)] (by decide)

private theorem case51node8 : ¬Holds A [0,1,3,8,12,45,47,48,50] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case51node7 hf hb hp avoid) (no_children A))
    [(1,3),(6,2),(7,2),(0,2),(3,6),(8,3),(4,3),(0,0)] (by decide)

private theorem case51node9 : ¬Holds A [0,1,3,45,47,48,50] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case51node4 hf hb hp avoid) (add_child (case51node6 hf hb hp avoid) (add_child (case51node8 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case51node10 : ¬Holds A [0,1,4,6,9,15,45,47,48,50] := by
  exact hinted_branch hf hb (hp 23 (by decide)) (no_children A)
    [(1,23),(6,10),(9,7),(4,12),(15,17),(0,10),(1,9),(0,16),(31,9),(4,6),(43,3),(6,4),(1,6),(47,2),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(9,7),(9,7),(1,9),(9,19),(0,10),(1,6),(0,16),(1,4),(4,2),(0,4),(6,4)] (by decide)

private theorem case51node11 : ¬Holds A [0,1,4,6,9,45,47,48,50] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (add_child (case51node10 hf hb hp avoid) (no_children A))
    [(6,4),(9,3),(6,5),(0,10),(4,3),(1,4),(0,10),(4,2),(9,20),(0,4),(0,2),(23,12),(24,13),(9,2),(8,2),(0,0),(4,3),(0,2),(0,10)] (by decide)

private theorem case51node12 : ¬Holds A [0,1,4,6,45,47,48,50] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case51node11 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case51node13 : ¬Holds A [0,1,45,47,48,50] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case51node9 hf hb hp avoid) (add_child (case51node4 hf hb hp avoid) (add_child (case51node12 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case51node14 : ¬Holds A [0,1,47,48,50] := by
  exact hinted_branch hf hb (hp 46 (by decide)) (add_child (case51node1 hf hb hp avoid) (add_child (case51node13 hf hb hp avoid) (no_children A)))
    [(46,2),(1,0),(44,4),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(128,1),(130,1),(132,1),(134,1),(136,1),(138,1),(44,4),(44,4),(47,2),(0,0),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1)] (by decide)

private theorem case51node15 : ¬Holds A [0,1,3,4,9,10,12,13,49,50] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,2),(9,5),(0,10),(9,2),(4,9),(3,10),(8,2),(1,4),(0,4),(3,2),(0,14),(4,24),(0,2),(9,21),(10,21),(12,2),(9,2),(0,10),(9,2),(3,2),(3,10),(8,2)] (by decide)

private theorem case51node16 : ¬Holds A [0,1,3,4,9,13,49,50] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (add_child (case51node15 hf hb hp avoid) (no_children A))
    [(9,3),(0,0),(3,7),(0,5),(1,4),(0,4),(3,2),(0,10),(4,24),(0,2),(13,19),(4,10),(0,0),(1,4),(3,2),(1,4),(0,4)] (by decide)

private theorem case51node17 : ¬Holds A [0,1,3,4,10,15,49,50] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case51node18 : ¬Holds A [0,1,3,4,49,50] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case51node16 hf hb hp avoid) (add_child (case51node17 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case51node19 : ¬Holds A [0,1,3,7,10,31,43,49,50] := by
  exact hinted_branch hf hb (hp 12 (by decide)) (no_children A)
    [(12,20),(7,4),(0,8),(3,7),(0,9),(3,8),(0,4),(1,3),(1,4),(10,21),(0,2),(3,21),(36,8),(7,4),(0,8),(0,4),(1,4),(0,2),(0,4)] (by decide)

private theorem case51node20 : ¬Holds A [0,1,3,7,10,49,50] := by
  exact hinted_branch hf hb (hp 19 (by decide)) (add_child (case51node19 hf hb hp avoid) (no_children A))
    [(1,10),(0,11),(3,8),(10,7),(7,9),(0,8),(7,4),(3,24),(3,5),(7,22),(29,11),(10,21),(0,0),(0,4),(1,3),(1,4),(51,1),(53,1),(55,1),(57,1),(3,8),(3,8),(7,4),(3,5),(0,8),(7,4),(1,3),(3,5),(7,22)] (by decide)

private theorem case51node21 : ¬Holds A [0,1,3,7,8,12,18,49,50] := by
  exact hinted_branch hf hb (hp 23 (by decide)) (no_children A)
    [(1,12),(12,7),(3,10),(7,12),(7,13),(8,11),(7,6),(8,5),(12,4),(0,8),(3,6),(18,17),(3,5),(8,3),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(18,4),(3,10),(7,6),(12,4),(3,6),(3,5),(7,2),(12,4),(1,3),(3,6),(18,17)] (by decide)

private theorem case51node22 : ¬Holds A [0,1,3,7,8,12,49,50] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case51node21 hf hb hp avoid) (no_children A))
    [(6,2),(1,3),(8,3),(7,2),(0,2),(3,5),(0,0),(3,2),(0,2),(7,2)] (by decide)

private theorem case51node23 : ¬Holds A [0,1,3,8,12,49,50] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case51node22 hf hb hp avoid) (no_children A))
    [(1,3),(6,2),(7,2),(0,2),(3,6),(8,3),(4,3),(0,0)] (by decide)

private theorem case51node24 : ¬Holds A [0,1,3,49,50] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case51node18 hf hb hp avoid) (add_child (case51node20 hf hb hp avoid) (add_child (case51node23 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case51node25 : ¬Holds A [0,1,4,6,9,13,49,50] := by
  exact hinted_branch hf hb (hp 20 (by decide)) (no_children A)
    [(6,8),(4,10),(0,10),(9,5),(4,13),(1,13),(4,6),(4,24),(6,4),(9,3),(30,11),(13,19),(4,3),(1,4),(48,2),(4,2),(52,1),(54,1),(56,1),(58,1),(60,1),(0,10),(0,10),(9,5),(6,4),(1,13),(4,3),(4,24),(6,4),(0,2),(10,21)] (by decide)

private theorem case51node26 : ¬Holds A [0,1,4,6,9,10,15,49,50] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(6,5),(10,4),(6,4),(9,2),(0,10),(1,10),(8,2),(1,4),(0,16),(4,2),(6,10),(0,4),(0,2),(4,24),(6,23),(6,4),(6,4),(8,2),(0,10),(1,10),(0,2),(1,4)] (by decide)

private theorem case51node27 : ¬Holds A [0,1,4,6,9,49,50] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case51node25 hf hb hp avoid) (add_child (case51node26 hf hb hp avoid) (no_children A)))
    [(4,2),(1,4),(0,4),(0,2),(0,0),(1,0),(0,4),(0,4)] (by decide)

private theorem case51node28 : ¬Holds A [0,1,4,6,49,50] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case51node27 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case51node29 : ¬Holds A [0,1,49,50] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case51node24 hf hb hp avoid) (add_child (case51node18 hf hb hp avoid) (add_child (case51node28 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case51node30 : ¬Holds A [0,1,50] := by
  exact hinted_branch hf hb (hp 49 (by decide)) (add_child (case51node14 hf hb hp avoid) (add_child (case51node29 hf hb hp avoid) (no_children A)))
    [(1,0),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(131,1),(133,1),(135,1),(137,1),(139,1),(141,1),(143,1),(145,1),(147,1),(0,0),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1),(70,1),(71,1),(72,1),(73,1)] (by decide)

private theorem case51node31 : ¬Holds A [0,2,3,5,11,31,38,41,42,47,48,50] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (no_children A)
    [(0,6),(12,20),(2,4),(3,3),(0,4),(2,10),(2,2),(5,7),(26,13),(0,2),(2,10),(2,4),(0,4),(2,2),(0,4),(15,17)] (by decide)

private theorem case51node32 : ¬Holds A [0,2,3,5,38,42,47,48,50] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (add_child (case51node31 hf hb hp avoid) (no_children A))
    [(0,22),(2,19),(0,20),(0,25),(29,10),(26,13),(3,13),(28,8),(37,6),(30,10),(0,0),(0,6),(42,4),(2,4),(47,2),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(2,19),(0,20),(0,25),(3,23),(26,13),(3,7),(3,3),(29,10),(12,19),(0,2)] (by decide)

private theorem case51node33 : ¬Holds A [0,2,3,5,9,11,12,45,47,48,50] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(11,2),(0,10),(5,8),(9,2),(3,10),(2,4),(3,3),(0,4),(25,11),(2,2),(9,19),(11,18),(0,2),(12,19),(11,2),(11,2),(0,10),(3,3),(9,2),(3,10),(0,2)] (by decide)

private theorem case51node34 : ¬Holds A [0,2,3,5,9,20,30,45,47,48,50] := by
  exact hinted_branch hf hb (hp 24 (by decide)) (no_children A)
    [(3,22),(20,4),(26,3),(9,19),(28,3),(9,11),(0,10),(31,8),(40,6),(42,4),(44,4),(45,2),(12,19),(2,10),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(20,6),(22,5),(0,10),(2,8),(9,6),(0,10),(0,6),(2,4),(0,4),(2,2),(5,5),(12,19)] (by decide)

private theorem case51node35 : ¬Holds A [0,2,3,5,9,45,47,48,50] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case51node33 hf hb hp avoid) (add_child (case51node34 hf hb hp avoid) (no_children A)))
    [(0,6),(0,0),(2,4),(3,3),(0,4),(3,7),(2,2),(3,22),(0,10),(0,2),(1,0),(2,4),(0,4),(2,2),(0,4),(3,7)] (by decide)

private theorem case51node36 : ¬Holds A [0,2,3,5,9,12,45,47,48,50] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(5,5),(0,10),(5,8),(0,6),(3,10),(2,4),(3,3),(0,4),(25,11),(2,2),(9,19),(9,20),(0,2),(12,19),(12,2),(11,2),(0,10),(3,3),(0,6),(3,10),(0,2)] (by decide)

private theorem case51node37 : ¬Holds A [0,2,3,5,12,18,45,47,48,50] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (no_children A)
    [(0,6),(0,10),(2,4),(3,3),(0,4),(12,4),(2,2),(12,7),(5,22),(0,2),(12,19),(2,4),(0,4),(2,2),(0,4),(12,4)] (by decide)

private theorem case51node38 : ¬Holds A [0,2,3,5,45,47,48,50] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case51node35 hf hb hp avoid) (add_child (case51node36 hf hb hp avoid) (add_child (case51node37 hf hb hp avoid) (no_children A))))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(2,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case51node39 : ¬Holds A [0,2,3,5,47,48,50] := by
  exact hinted_branch hf hb (hp 46 (by decide)) (add_child (case51node32 hf hb hp avoid) (add_child (case51node38 hf hb hp avoid) (no_children A)))
    [(46,2),(1,0),(44,4),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(128,1),(130,1),(132,1),(134,1),(136,1),(138,1),(44,4),(44,4),(47,2),(0,0),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1)] (by decide)

private theorem case51node40 : ¬Holds A [0,2,3,5,9,11,49,50] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (no_children A)
    [(5,23),(9,21),(9,21),(11,20),(11,13),(0,12),(9,13),(2,10),(3,9),(0,10),(5,7),(2,8),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(3,24),(9,21),(11,20),(3,9),(5,7),(3,7),(9,3),(3,9),(0,10),(3,3),(2,8),(3,7),(0,2)] (by decide)

private theorem case51node41 : ¬Holds A [0,2,3,5,9,11,14,49,50] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(2,8),(11,4),(0,10),(9,3),(2,10),(2,13),(9,2),(5,10),(2,4),(3,3),(0,4),(27,12),(2,2),(9,21),(11,20),(0,2),(48,2),(11,4),(0,10),(9,2),(2,4),(0,4),(2,2),(5,10),(2,4)] (by decide)

private theorem case51node42 : ¬Holds A [0,2,3,5,9,14,20,49,50] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(5,5),(9,4),(11,4),(0,6),(14,4),(2,4),(3,3),(0,4),(9,21),(2,2),(5,10),(5,16),(0,2),(14,7),(2,10),(3,7),(3,3),(14,4),(2,4),(0,2)] (by decide)

private theorem case51node43 : ¬Holds A [0,2,3,5,9,49,50] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case51node40 hf hb hp avoid) (add_child (case51node41 hf hb hp avoid) (add_child (case51node42 hf hb hp avoid) (no_children A))))
    [(2,4),(3,3),(0,4),(1,0),(2,2),(5,5),(2,0),(0,2),(2,8),(5,2),(2,2),(0,0),(2,2)] (by decide)

private theorem case51node44 : ¬Holds A [0,2,3,5,9,12,34,49,50] := by
  exact hinted_branch hf hb (hp 29 (by decide)) (no_children A)
    [(9,21),(28,4),(12,20),(3,24),(25,13),(0,13),(12,12),(36,8),(3,10),(2,19),(5,8),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(5,23),(12,20),(12,12),(3,10),(5,8),(12,12),(9,4),(5,5),(2,10),(5,8),(3,3),(0,18),(2,8),(0,2)] (by decide)

private theorem case51node45 : ¬Holds A [0,2,3,5,9,12,49,50] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (add_child (case51node44 hf hb hp avoid) (no_children A))
    [(0,10),(5,8),(12,5),(9,4),(2,11),(5,5),(0,13),(0,26),(0,6),(5,23),(2,4),(3,3),(0,4),(12,20),(2,2),(48,2),(0,0),(52,1),(54,1),(2,8),(12,3),(9,4),(10,3),(2,4),(0,4),(2,2),(0,6),(5,23)] (by decide)

private theorem case51node46 : ¬Holds A [0,2,3,5,12,17,18,49,50] := by
  exact hinted_branch hf hb (hp 33 (by decide)) (no_children A)
    [(3,16),(2,16),(5,14),(0,19),(5,13),(18,11),(5,23),(12,15),(0,26),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(5,14),(5,13),(18,10),(5,13),(18,6),(3,10),(17,2),(0,26),(12,4),(13,6),(12,6),(0,10),(3,3),(17,2),(48,2),(0,2)] (by decide)

private theorem case51node47 : ¬Holds A [0,2,3,5,12,18,49,50] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case51node46 hf hb hp avoid) (no_children A))
    [(3,3),(0,4),(0,10),(2,2),(12,4),(0,0),(0,2),(3,10),(0,4),(0,10),(0,2)] (by decide)

private theorem case51node48 : ¬Holds A [0,2,3,5,49,50] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case51node43 hf hb hp avoid) (add_child (case51node45 hf hb hp avoid) (add_child (case51node47 hf hb hp avoid) (no_children A))))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(2,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case51node49 : ¬Holds A [0,2,3,5,50] := by
  exact hinted_branch hf hb (hp 49 (by decide)) (add_child (case51node39 hf hb hp avoid) (add_child (case51node48 hf hb hp avoid) (no_children A)))
    [(1,0),(51,1),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(131,1),(133,1),(135,1),(137,1),(139,1),(141,1),(143,1),(145,1),(147,1),(0,0),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1),(70,1),(71,1),(72,1),(73,1)] (by decide)

private theorem case51node50 : ¬Holds A [0,2,3,8,9,11,12,17,50] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(11,2),(8,4),(9,4),(8,2),(3,10),(11,7),(7,2),(0,4),(2,4),(2,2),(11,7),(0,13),(0,2),(8,10),(8,4),(9,4),(7,2),(2,4),(0,10),(0,2)] (by decide)

private theorem case51node51 : ¬Holds A [0,2,3,8,9,11,12,50] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case51node50 hf hb hp avoid) (no_children A))
    [(7,2),(0,4),(2,4),(2,2),(9,4),(0,0),(0,2),(8,4),(0,4),(2,4),(0,2)] (by decide)

private theorem case51node52 : ¬Holds A [0,2,3,8,11,12,50] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case51node51 hf hb hp avoid) (no_children A))
    [(10,2),(0,0),(8,4),(11,2),(0,4),(2,4),(2,2),(0,13),(2,25),(0,2),(2,10),(0,0),(0,4),(2,2),(0,4),(2,4)] (by decide)

private theorem case51node53 : ¬Holds A [0,2,3,8,12,50] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case51node52 hf hb hp avoid) (no_children A))
    [(2,4),(2,2),(7,2),(0,0),(0,2),(8,3),(2,2),(0,2)] (by decide)

private theorem case51node54 : ¬Holds A [0,2,3,50] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case51node49 hf hb hp avoid) (add_child (case51node53 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case51node55 : ¬Holds A [0,50] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case51node30 hf hb hp avoid) (add_child (case51node54 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case51node56 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 50 (by decide)) (add_child (case51node55 hf hb hp avoid) (no_children A))
    [(0,0),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(128,1),(130,1),(132,1),(134,1),(136,1),(138,1),(140,1),(142,1),(144,1),(146,1),(148,1),(150,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1),(70,1),(71,1),(72,1),(73,1),(74,1),(75,1)] (by decide)

private theorem case51node57 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case51node56 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified51 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 51))
    (hp : ∀ x<51, Protected A x) : ∃ s∈boundaryCatalog 51, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case51node57 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 52)) (hp : ∀ x<52, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 52, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case52node0 : ¬Holds A [0,1,11,33,39,40,43,48,49,51] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (no_children A)
    [(1,11),(23,11),(23,11),(27,7),(25,5),(26,8),(27,7),(35,5),(37,4),(30,10),(39,2),(32,9),(45,4),(47,2),(35,5),(33,4),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(0,12),(11,7),(15,10),(17,9),(26,8),(27,7),(0,8),(29,11),(30,10),(31,10)] (by decide)

private theorem case52node1 : ¬Holds A [0,1,39,40,43,48,49,51] := by
  exact hinted_branch hf hb (hp 22 (by decide)) (add_child (case52node0 hf hb hp avoid) (no_children A))
    [(1,22),(0,25),(1,20),(1,25),(30,10),(32,9),(28,7),(29,8),(38,2),(31,10),(32,9),(40,5),(40,4),(35,5),(48,2),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(1,20),(1,20),(1,25),(1,26),(27,13),(16,13),(1,8),(30,10),(31,10),(0,2),(0,0)] (by decide)

private theorem case52node2 : ¬Holds A [0,1,39,43,48,49,51] := by
  exact hinted_branch hf hb (hp 40 (by decide)) (add_child (case52node1 hf hb hp avoid) (no_children A))
    [(0,0),(41,2),(42,2),(43,4),(39,6),(48,2),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(39,3),(36,4),(37,7),(39,6),(45,4),(43,4),(47,2),(0,25),(1,22),(48,2),(29,11),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1)] (by decide)

private theorem case52node3 : ¬Holds A [0,1,3,4,9,13,46,48,49,51] := by
  exact hinted_branch hf hb (hp 30 (by decide)) (no_children A)
    [(9,22),(13,19),(13,20),(3,25),(0,14),(1,13),(36,7),(44,3),(4,10),(3,19),(48,2),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(13,19),(0,14),(0,25),(4,10),(1,13),(0,10),(9,8),(4,6),(3,10),(0,11),(0,5),(0,4),(43,4),(0,2),(45,4)] (by decide)

private theorem case52node4 : ¬Holds A [0,1,3,4,10,15,46,48,49,51] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case52node5 : ¬Holds A [0,1,3,4,46,48,49,51] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case52node3 hf hb hp avoid) (add_child (case52node4 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case52node6 : ¬Holds A [0,1,3,7,10,35,46,48,49,51] := by
  exact hinted_branch hf hb (hp 28 (by decide)) (no_children A)
    [(10,19),(10,20),(3,24),(1,25),(24,12),(0,24),(34,7),(35,8),(44,3),(1,10),(1,18),(48,2),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(10,20),(24,12),(22,14),(0,11),(3,16),(10,7),(0,8),(0,11),(1,10),(1,18),(0,4),(1,4),(0,2),(0,8)] (by decide)

private theorem case52node7 : ¬Holds A [0,1,3,7,10,46,48,49,51] := by
  exact hinted_branch hf hb (hp 19 (by decide)) (add_child (case52node6 hf hb hp avoid) (no_children A))
    [(1,10),(0,11),(3,8),(10,7),(7,9),(0,8),(7,4),(3,24),(3,5),(28,10),(29,11),(41,6),(43,4),(0,4),(46,2),(1,4),(0,0),(53,1),(55,1),(57,1),(3,8),(3,8),(7,4),(3,5),(0,8),(7,4),(1,3),(3,5),(10,19)] (by decide)

private theorem case52node8 : ¬Holds A [0,1,3,7,8,12,46,48,49,51] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (no_children A)
    [(7,2),(10,2),(11,2),(6,2),(1,3),(1,4),(1,8),(0,2),(7,6),(8,20),(8,3),(1,3),(6,2),(1,3)] (by decide)

private theorem case52node9 : ¬Holds A [0,1,3,8,12,46,48,49,51] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case52node8 hf hb hp avoid) (no_children A))
    [(1,3),(6,2),(7,2),(0,2),(3,6),(8,3),(4,3),(0,0)] (by decide)

private theorem case52node10 : ¬Holds A [0,1,3,46,48,49,51] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case52node5 hf hb hp avoid) (add_child (case52node7 hf hb hp avoid) (add_child (case52node9 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case52node11 : ¬Holds A [0,1,4,6,9,15,46,48,49,51] := by
  exact hinted_branch hf hb (hp 30 (by decide)) (no_children A)
    [(0,16),(1,15),(15,18),(15,19),(4,12),(15,11),(36,7),(44,3),(6,17),(9,7),(48,2),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(1,15),(4,12),(6,10),(4,12),(15,6),(0,10),(9,8),(4,6),(6,4),(10,6),(4,3),(0,10),(43,4),(0,2),(45,4)] (by decide)

private theorem case52node12 : ¬Holds A [0,1,4,6,9,46,48,49,51] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case52node11 hf hb hp avoid) (no_children A))
    [(0,0),(4,6),(9,5),(6,4),(1,6),(0,11),(6,22),(4,3),(1,4),(0,25),(4,2),(26,12),(0,4),(0,2),(43,4),(45,4),(4,6),(9,3),(6,4),(7,3),(4,2),(0,4),(4,3)] (by decide)

private theorem case52node13 : ¬Holds A [0,1,4,6,46,48,49,51] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case52node12 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case52node14 : ¬Holds A [0,1,46,48,49,51] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case52node10 hf hb hp avoid) (add_child (case52node5 hf hb hp avoid) (add_child (case52node13 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case52node15 : ¬Holds A [0,1,48,49,51] := by
  exact hinted_branch hf hb (hp 47 (by decide)) (add_child (case52node2 hf hb hp avoid) (add_child (case52node14 hf hb hp avoid) (no_children A)))
    [(47,2),(1,0),(45,4),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(131,1),(133,1),(135,1),(137,1),(139,1),(141,1),(45,4),(45,4),(48,2),(0,0),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1),(70,1)] (by decide)

private theorem case52node16 : ¬Holds A [0,1,3,4,9,13,33,48,50,51] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (no_children A)
    [(9,13),(4,10),(13,7),(0,10),(9,5),(0,14),(3,7),(4,6),(29,5),(30,10),(9,3),(13,20),(45,4),(0,5),(48,2),(0,4),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(4,10),(9,5),(3,7),(9,5),(9,3),(3,7),(1,4),(3,2),(12,19),(9,3)] (by decide)

private theorem case52node17 : ¬Holds A [0,1,3,4,9,13,50,51] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (add_child (case52node16 hf hb hp avoid) (no_children A))
    [(0,10),(9,5),(4,10),(3,7),(4,6),(3,11),(0,13),(9,3),(0,14),(4,24),(0,5),(1,4),(0,4),(3,2),(13,20),(0,0),(0,2),(52,1),(54,1),(13,4),(4,6),(9,4),(4,6),(0,5),(0,4),(9,3),(0,2),(4,24)] (by decide)

private theorem case52node18 : ¬Holds A [0,1,3,4,10,15,50,51] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case52node19 : ¬Holds A [0,1,3,4,50,51] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case52node17 hf hb hp avoid) (add_child (case52node18 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case52node20 : ¬Holds A [0,1,3,7,10,23,31,35,50,51] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (no_children A)
    [(3,5),(7,4),(7,4),(0,8),(15,5),(0,4),(1,3),(1,4),(19,5),(0,2),(7,15),(31,3),(1,12),(7,4),(1,3),(7,9),(0,4)] (by decide)

private theorem case52node21 : ¬Holds A [0,1,3,7,10,15,39,50,51] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(1,3),(1,4),(9,4),(0,2),(3,5),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case52node22 : ¬Holds A [0,1,3,7,10,50,51] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (add_child (case52node20 hf hb hp avoid) (add_child (case52node21 hf hb hp avoid) (no_children A)))
    [(3,25),(7,23),(7,23),(10,21),(0,0),(7,16),(3,19),(0,11),(35,9),(0,19),(3,8),(49,2),(1,0),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(0,26),(7,23),(10,21),(1,10),(3,8),(15,19),(7,4),(3,5),(0,10),(3,8),(1,3),(1,0),(0,8)] (by decide)

private theorem case52node23 : ¬Holds A [0,1,3,7,8,12,50,51] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (no_children A)
    [(7,2),(10,2),(11,2),(6,2),(1,3),(1,4),(1,8),(0,2),(7,6),(3,25),(8,3),(1,3),(6,2),(1,3)] (by decide)

private theorem case52node24 : ¬Holds A [0,1,3,8,12,50,51] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case52node23 hf hb hp avoid) (no_children A))
    [(1,3),(6,2),(7,2),(0,2),(3,6),(8,3),(4,3),(0,0)] (by decide)

private theorem case52node25 : ¬Holds A [0,1,3,50,51] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case52node19 hf hb hp avoid) (add_child (case52node22 hf hb hp avoid) (add_child (case52node24 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case52node26 : ¬Holds A [0,1,4,6,9,13,50,51] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (no_children A)
    [(0,10),(9,5),(6,8),(9,7),(4,6),(6,23),(6,4),(9,3),(0,14),(4,24),(4,3),(1,4),(9,22),(4,2),(13,20),(0,4),(0,2),(52,1),(54,1),(13,4),(4,6),(6,4),(6,5),(4,3),(6,4),(9,3),(0,2),(4,24)] (by decide)

private theorem case52node27 : ¬Holds A [0,1,4,6,9,10,15,50,51] := by
  exact hinted_branch hf hb (hp 14 (by decide)) (no_children A)
    [(6,5),(10,4),(6,4),(9,2),(0,10),(1,10),(8,2),(1,4),(0,16),(4,2),(6,10),(0,4),(0,2),(4,24),(6,23),(6,4),(6,4),(8,2),(0,10),(1,10),(0,2),(1,4)] (by decide)

private theorem case52node28 : ¬Holds A [0,1,4,6,9,50,51] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case52node26 hf hb hp avoid) (add_child (case52node27 hf hb hp avoid) (no_children A)))
    [(4,2),(1,4),(0,4),(0,2),(0,0),(1,0),(0,4),(0,4)] (by decide)

private theorem case52node29 : ¬Holds A [0,1,4,6,50,51] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case52node28 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case52node30 : ¬Holds A [0,1,50,51] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case52node25 hf hb hp avoid) (add_child (case52node19 hf hb hp avoid) (add_child (case52node29 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case52node31 : ¬Holds A [0,1,51] := by
  exact hinted_branch hf hb (hp 50 (by decide)) (add_child (case52node15 hf hb hp avoid) (add_child (case52node30 hf hb hp avoid) (no_children A)))
    [(1,0),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(128,1),(130,1),(132,1),(134,1),(136,1),(138,1),(140,1),(142,1),(144,1),(146,1),(148,1),(150,1),(0,0),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1),(70,1),(71,1),(72,1),(73,1),(74,1),(75,1)] (by decide)

private theorem case52node32 : ¬Holds A [0,2,3,5,39,43,48,49,51] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (no_children A)
    [(3,19),(5,18),(3,21),(27,13),(29,11),(3,24),(27,7),(35,5),(37,7),(30,10),(39,3),(0,6),(45,4),(47,2),(3,3),(0,4),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(5,18),(3,21),(5,20),(2,24),(3,24),(3,7),(3,3),(29,11),(30,10),(0,2)] (by decide)

private theorem case52node33 : ¬Holds A [0,2,3,5,9,11,12,46,48,49,51] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(11,2),(0,10),(5,8),(9,2),(3,10),(2,4),(3,3),(0,4),(2,24),(2,2),(27,13),(41,6),(0,2),(45,4),(11,2),(11,2),(0,10),(3,3),(9,2),(3,10),(0,2)] (by decide)

private theorem case52node34 : ¬Holds A [0,2,3,5,9,46,48,49,51] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case52node33 hf hb hp avoid) (no_children A))
    [(0,6),(0,0),(2,4),(3,3),(0,4),(3,7),(2,2),(2,23),(0,10),(0,2),(9,22),(2,4),(0,4),(2,2),(0,4),(3,7)] (by decide)

private theorem case52node35 : ¬Holds A [0,2,3,5,9,12,46,48,49,51] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(5,5),(0,10),(5,8),(0,6),(3,10),(2,4),(3,3),(0,4),(2,24),(2,2),(27,13),(41,6),(0,2),(45,4),(12,2),(11,2),(0,10),(3,3),(0,6),(3,10),(0,2)] (by decide)

private theorem case52node36 : ¬Holds A [0,2,3,5,12,18,46,48,49,51] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (no_children A)
    [(0,6),(0,10),(2,4),(3,3),(0,4),(12,4),(2,2),(12,7),(3,24),(0,2),(12,19),(2,4),(0,4),(2,2),(0,4),(12,4)] (by decide)

private theorem case52node37 : ¬Holds A [0,2,3,5,46,48,49,51] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case52node34 hf hb hp avoid) (add_child (case52node35 hf hb hp avoid) (add_child (case52node36 hf hb hp avoid) (no_children A))))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(2,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case52node38 : ¬Holds A [0,2,3,5,48,49,51] := by
  exact hinted_branch hf hb (hp 47 (by decide)) (add_child (case52node32 hf hb hp avoid) (add_child (case52node37 hf hb hp avoid) (no_children A)))
    [(47,2),(1,0),(45,4),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(131,1),(133,1),(135,1),(137,1),(139,1),(141,1),(45,4),(45,4),(48,2),(0,0),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1),(70,1)] (by decide)

private theorem case52node39 : ¬Holds A [0,2,3,5,9,21,50,51] := by
  exact hinted_branch hf hb (hp 25 (by decide)) (no_children A)
    [(0,26),(21,4),(3,25),(5,24),(9,13),(5,16),(5,17),(0,10),(9,13),(2,8),(3,7),(21,16),(49,2),(3,10),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(2,25),(3,25),(5,24),(5,13),(3,7),(5,5),(0,10),(9,13),(3,3),(3,7),(21,16),(0,2)] (by decide)

private theorem case52node40 : ¬Holds A [0,2,3,5,9,50,51] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case52node39 hf hb hp avoid) (no_children A))
    [(3,7),(2,8),(5,5),(0,10),(3,9),(0,6),(3,25),(2,4),(3,3),(0,4),(0,26),(2,2),(27,13),(5,24),(0,2),(9,22),(5,5),(9,3),(0,10),(3,3),(0,6),(0,0),(0,2)] (by decide)

private theorem case52node41 : ¬Holds A [0,2,3,5,9,12,50,51] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(5,5),(0,10),(5,8),(0,6),(3,10),(2,4),(3,3),(0,4),(0,26),(2,2),(27,13),(5,24),(0,2),(9,22),(12,2),(11,2),(0,10),(3,3),(0,6),(3,10),(0,2)] (by decide)

private theorem case52node42 : ¬Holds A [0,2,3,5,12,13,17,18,50,51] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (no_children A)
    [(11,2),(0,6),(13,3),(12,2),(17,2),(16,2),(13,6),(2,2),(17,2),(5,13),(0,2),(12,6),(5,5),(3,3),(12,2),(3,3),(0,2)] (by decide)

private theorem case52node43 : ¬Holds A [0,2,3,5,12,17,18,50,51] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (add_child (case52node42 hf hb hp avoid) (no_children A))
    [(2,4),(3,3),(0,4),(11,4),(2,2),(0,0),(14,4),(0,2),(16,2),(5,2),(2,2),(5,7),(2,2)] (by decide)

private theorem case52node44 : ¬Holds A [0,2,3,5,12,18,50,51] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case52node43 hf hb hp avoid) (no_children A))
    [(3,3),(0,4),(0,10),(2,2),(12,4),(0,0),(0,2),(3,10),(0,4),(0,10),(0,2)] (by decide)

private theorem case52node45 : ¬Holds A [0,2,3,5,50,51] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case52node40 hf hb hp avoid) (add_child (case52node41 hf hb hp avoid) (add_child (case52node44 hf hb hp avoid) (no_children A))))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(2,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case52node46 : ¬Holds A [0,2,3,5,51] := by
  exact hinted_branch hf hb (hp 50 (by decide)) (add_child (case52node38 hf hb hp avoid) (add_child (case52node45 hf hb hp avoid) (no_children A)))
    [(1,0),(52,1),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(128,1),(130,1),(132,1),(134,1),(136,1),(138,1),(140,1),(142,1),(144,1),(146,1),(148,1),(150,1),(0,0),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1),(70,1),(71,1),(72,1),(73,1),(74,1),(75,1)] (by decide)

private theorem case52node47 : ¬Holds A [0,2,3,8,9,11,12,17,51] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(11,2),(8,4),(9,4),(8,2),(3,10),(11,7),(7,2),(0,4),(2,4),(2,2),(11,7),(0,13),(0,2),(8,10),(8,4),(9,4),(7,2),(2,4),(0,10),(0,2)] (by decide)

private theorem case52node48 : ¬Holds A [0,2,3,8,9,11,12,51] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case52node47 hf hb hp avoid) (no_children A))
    [(7,2),(0,4),(2,4),(2,2),(9,4),(0,0),(0,2),(8,4),(0,4),(2,4),(0,2)] (by decide)

private theorem case52node49 : ¬Holds A [0,2,3,8,11,12,51] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (add_child (case52node48 hf hb hp avoid) (no_children A))
    [(0,0),(10,2),(11,2),(0,4),(11,2),(2,2),(3,10),(8,5),(0,2),(3,25),(10,2),(3,3),(0,4),(0,2)] (by decide)

private theorem case52node50 : ¬Holds A [0,2,3,8,12,51] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case52node49 hf hb hp avoid) (no_children A))
    [(2,4),(2,2),(7,2),(0,0),(0,2),(8,3),(2,2),(0,2)] (by decide)

private theorem case52node51 : ¬Holds A [0,2,3,51] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case52node46 hf hb hp avoid) (add_child (case52node50 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case52node52 : ¬Holds A [0,51] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case52node31 hf hb hp avoid) (add_child (case52node51 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case52node53 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 51 (by decide)) (add_child (case52node52 hf hb hp avoid) (no_children A))
    [(0,0),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(131,1),(133,1),(135,1),(137,1),(139,1),(141,1),(143,1),(145,1),(147,1),(149,1),(151,1),(153,1),(52,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1),(70,1),(71,1),(72,1),(73,1),(74,1),(75,1),(76,1)] (by decide)

private theorem case52node54 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case52node53 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified52 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 52))
    (hp : ∀ x<52, Protected A x) : ∃ s∈boundaryCatalog 52, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case52node54 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

section
variable {A : ℕ → Prop} (hf : NoThree A)
variable (hb : Between A (some 53)) (hp : ∀ x<53, Protected A x)
variable (avoid : ∀ s∈boundaryCatalog 53, ¬(∀ x, A x ↔ x∈s))
include hf hb hp avoid

private theorem case53node0 : ¬Holds A [0,1,12,17,27,40,41,43,44,49,50,52] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (no_children A)
    [(5,23),(1,4),(7,6),(0,2),(9,5),(10,18),(0,4),(7,6)] (by decide)

private theorem case53node1 : ¬Holds A [0,1,40,41,43,44,49,50,52] := by
  exact hinted_branch hf hb (hp 22 (by decide)) (add_child (case53node0 hf hb hp avoid) (no_children A))
    [(1,22),(1,21),(0,21),(28,13),(30,11),(32,10),(28,7),(36,5),(38,4),(31,10),(40,2),(33,9),(40,4),(48,2),(36,5),(37,4),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(0,21),(0,21),(1,25),(0,27),(0,0),(16,13),(1,8),(30,11),(31,10),(0,2),(33,9)] (by decide)

private theorem case53node2 : ¬Holds A [0,1,40,44,49,50,52] := by
  exact hinted_branch hf hb (hp 42 (by decide)) (add_child (case53node1 hf hb hp avoid) (no_children A))
    [(40,3),(0,0),(46,4),(48,2),(46,4),(44,4),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(0,0),(38,7),(36,5),(46,4),(44,4),(48,2),(28,13),(0,27),(49,2),(0,23),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1)] (by decide)

private theorem case53node3 : ¬Holds A [0,1,3,4,9,13,47,49,50,52] := by
  exact hinted_branch hf hb (hp 22 (by decide)) (no_children A)
    [(4,10),(3,11),(0,14),(13,7),(0,10),(9,5),(4,13),(3,7),(4,6),(31,10),(42,6),(9,3),(46,4),(47,2),(0,5),(1,4),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(3,11),(0,10),(13,4),(4,6),(9,5),(10,4),(0,5),(0,4),(13,19),(0,2),(9,3)] (by decide)

private theorem case53node4 : ¬Holds A [0,1,3,4,10,15,47,49,50,52] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case53node5 : ¬Holds A [0,1,3,4,47,49,50,52] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case53node3 hf hb hp avoid) (add_child (case53node4 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case53node6 : ¬Holds A [0,1,3,7,10,47,49,50,52] := by
  exact hinted_branch hf hb (hp 19 (by decide)) (no_children A)
    [(1,10),(0,11),(3,8),(10,7),(7,9),(0,8),(7,4),(3,24),(3,5),(7,22),(29,11),(30,12),(10,22),(45,3),(1,3),(1,4),(49,2),(53,1),(55,1),(57,1),(3,8),(3,8),(7,4),(3,5),(0,8),(7,4),(1,3),(3,5),(7,22)] (by decide)

private theorem case53node7 : ¬Holds A [0,1,3,8,12,47,49,50,52] := by
  exact hinted_branch hf hb (hp 32 (by decide)) (no_children A)
    [(12,21),(12,20),(8,23),(29,10),(28,13),(37,6),(44,4),(46,4),(47,2),(1,12),(42,6),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(12,20),(8,23),(8,22),(0,13),(27,11),(26,13),(3,23),(8,5),(1,12),(42,6),(8,3),(44,4),(45,3),(46,4),(0,2),(47,2)] (by decide)

private theorem case53node8 : ¬Holds A [0,1,3,47,49,50,52] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case53node5 hf hb hp avoid) (add_child (case53node6 hf hb hp avoid) (add_child (case53node7 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case53node9 : ¬Holds A [0,1,4,6,9,13,15,47,49,50,52] := by
  exact hinted_branch hf hb (hp 21 (by decide)) (no_children A)
    [(9,7),(6,8),(15,5),(0,10),(13,3),(6,11),(4,24),(13,2),(1,15),(6,4),(9,3),(15,18),(45,3),(4,3),(1,4),(49,2),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(6,8),(13,3),(0,10),(13,3),(9,3),(4,24),(13,2),(4,2),(0,4),(9,3)] (by decide)

private theorem case53node10 : ¬Holds A [0,1,4,6,9,15,47,49,50,52] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (add_child (case53node9 hf hb hp avoid) (no_children A))
    [(0,0),(6,4),(1,6),(4,7),(9,7),(4,3),(1,4),(4,24),(4,2),(15,17),(0,4),(0,2),(25,13),(4,12),(6,4),(1,6),(1,4),(4,2),(4,3),(1,4)] (by decide)

private theorem case53node11 : ¬Holds A [0,1,4,6,9,47,49,50,52] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case53node10 hf hb hp avoid) (no_children A))
    [(0,0),(4,6),(9,5),(6,4),(1,6),(0,11),(4,24),(4,3),(1,4),(1,24),(4,2),(0,27),(0,4),(0,2),(9,21),(45,3),(4,6),(9,3),(6,4),(7,3),(4,2),(0,4),(4,3)] (by decide)

private theorem case53node12 : ¬Holds A [0,1,4,6,47,49,50,52] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case53node11 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case53node13 : ¬Holds A [0,1,47,49,50,52] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case53node8 hf hb hp avoid) (add_child (case53node5 hf hb hp avoid) (add_child (case53node12 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case53node14 : ¬Holds A [0,1,49,50,52] := by
  exact hinted_branch hf hb (hp 48 (by decide)) (add_child (case53node2 hf hb hp avoid) (add_child (case53node13 hf hb hp avoid) (no_children A)))
    [(48,2),(1,0),(46,4),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(128,1),(130,1),(132,1),(134,1),(136,1),(138,1),(140,1),(142,1),(144,1),(46,4),(46,4),(49,2),(0,0),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1),(70,1),(71,1),(72,1)] (by decide)

private theorem case53node15 : ¬Holds A [0,1,3,4,9,10,13,51,52] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (no_children A)
    [(3,25),(0,14),(1,13),(9,22),(3,11),(4,10),(9,13),(0,11),(35,9),(0,10),(9,5),(10,4),(3,7),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(1,13),(3,11),(9,22),(1,10),(9,5),(3,7),(0,11),(9,2),(0,10),(1,4),(3,2),(3,7),(4,6)] (by decide)

private theorem case53node16 : ¬Holds A [0,1,3,4,9,13,51,52] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case53node15 hf hb hp avoid) (no_children A))
    [(0,0),(11,2),(12,2),(1,4),(0,4),(3,2),(4,10),(9,5),(0,2),(4,25),(9,22),(9,3),(4,3),(1,4),(0,2),(3,2)] (by decide)

private theorem case53node17 : ¬Holds A [0,1,3,4,10,15,51,52] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (no_children A)
    [(0,4),(3,2),(0,5),(9,4),(0,2),(4,7),(12,4),(3,2),(0,2),(3,7)] (by decide)

private theorem case53node18 : ¬Holds A [0,1,3,4,51,52] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case53node16 hf hb hp avoid) (add_child (case53node17 hf hb hp avoid) (no_children A)))
    [(3,2),(0,4),(1,4),(0,2),(0,0),(1,0),(0,4),(1,4)] (by decide)

private theorem case53node19 : ¬Holds A [0,1,3,7,9,10,21,51,52] := by
  exact hinted_branch hf hb (hp 11 (by decide)) (no_children A)
    [(9,2),(7,4),(7,4),(7,2),(3,7),(0,4),(1,3),(1,4),(1,10),(0,2),(10,22),(9,13),(3,10),(7,4),(7,2),(3,7),(0,4)] (by decide)

private theorem case53node20 : ¬Holds A [0,1,3,7,9,10,51,52] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case53node19 hf hb hp avoid) (no_children A))
    [(3,7),(0,8),(7,4),(0,10),(9,2),(0,11),(3,25),(7,2),(10,22),(0,4),(1,3),(1,4),(27,13),(0,2),(7,23),(9,22),(7,4),(9,2),(0,10),(9,2),(1,3),(0,0),(7,2)] (by decide)

private theorem case53node21 : ¬Holds A [0,1,3,7,9,10,12,51,52] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(10,3),(7,4),(0,10),(9,2),(0,11),(3,10),(7,2),(1,12),(0,4),(1,3),(1,4),(27,13),(0,2),(7,23),(9,22),(12,2),(9,2),(0,10),(9,2),(1,3),(3,10),(7,2)] (by decide)

private theorem case53node22 : ¬Holds A [0,1,3,7,10,12,18,51,52] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (no_children A)
    [(8,3),(0,10),(0,4),(10,2),(1,4),(7,4),(0,2),(12,4),(12,7),(0,4),(0,4),(0,2),(1,4)] (by decide)

private theorem case53node23 : ¬Holds A [0,1,3,7,10,51,52] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case53node20 hf hb hp avoid) (add_child (case53node21 hf hb hp avoid) (add_child (case53node22 hf hb hp avoid) (no_children A))))
    [(0,4),(1,3),(1,4),(1,0),(0,2),(3,5),(2,0),(3,2),(0,2),(0,0)] (by decide)

private theorem case53node24 : ¬Holds A [0,1,3,7,8,12,51,52] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (no_children A)
    [(7,2),(10,2),(11,2),(6,2),(1,3),(1,4),(1,8),(0,2),(7,6),(3,25),(8,3),(1,3),(6,2),(1,3)] (by decide)

private theorem case53node25 : ¬Holds A [0,1,3,8,12,51,52] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case53node24 hf hb hp avoid) (no_children A))
    [(1,3),(6,2),(7,2),(0,2),(3,6),(8,3),(4,3),(0,0)] (by decide)

private theorem case53node26 : ¬Holds A [0,1,3,51,52] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case53node18 hf hb hp avoid) (add_child (case53node23 hf hb hp avoid) (add_child (case53node25 hf hb hp avoid) (no_children A))))
    [(0,0),(1,3),(0,2),(1,0),(2,0),(0,2),(0,2)] (by decide)

private theorem case53node27 : ¬Holds A [0,1,4,6,9,10,13,51,52] := by
  exact hinted_branch hf hb (hp 16 (by decide)) (no_children A)
    [(10,4),(13,3),(6,5),(1,10),(6,4),(9,2),(4,10),(9,22),(8,2),(1,4),(0,14),(4,2),(28,13),(0,4),(0,2),(10,22),(13,20),(13,2),(12,2),(1,10),(8,2),(9,2),(4,10),(0,2),(8,2)] (by decide)

private theorem case53node28 : ¬Holds A [0,1,4,6,9,13,51,52] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case53node27 hf hb hp avoid) (no_children A))
    [(0,0),(11,2),(12,2),(1,4),(4,6),(4,2),(4,10),(0,4),(0,2),(4,25),(6,8),(4,3),(4,3),(1,4),(0,2),(4,2)] (by decide)

private theorem case53node29 : ¬Holds A [0,1,4,6,9,10,15,51,52] := by
  exact hinted_branch hf hb (hp 28 (by decide)) (no_children A)
    [(4,25),(1,15),(4,12),(10,22),(6,10),(15,19),(10,13),(9,7),(10,6),(1,10),(0,10),(50,2),(4,7),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(4,12),(6,10),(10,22),(10,6),(0,10),(4,7),(6,5),(6,4),(1,10),(8,2),(1,9),(4,7),(0,2),(6,5)] (by decide)

private theorem case53node30 : ¬Holds A [0,1,4,6,9,51,52] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case53node28 hf hb hp avoid) (add_child (case53node29 hf hb hp avoid) (no_children A)))
    [(4,2),(1,4),(0,4),(0,2),(0,0),(1,0),(0,4),(0,4)] (by decide)

private theorem case53node31 : ¬Holds A [0,1,4,6,51,52] := by
  exact hinted_branch hf hb (hp 3 (by decide)) (add_child (case53node30 hf hb hp avoid) (no_children A))
    [(0,4),(0,2),(4,2),(0,0),(0,2)] (by decide)

private theorem case53node32 : ¬Holds A [0,1,51,52] := by
  exact hinted_branch hf hb (hp 2 (by decide)) (add_child (case53node26 hf hb hp avoid) (add_child (case53node18 hf hb hp avoid) (add_child (case53node31 hf hb hp avoid) (no_children A))))
    [(0,2),(1,0),(2,0),(0,0)] (by decide)

private theorem case53node33 : ¬Holds A [0,1,52] := by
  exact hinted_branch hf hb (hp 51 (by decide)) (add_child (case53node14 hf hb hp avoid) (add_child (case53node32 hf hb hp avoid) (no_children A)))
    [(1,0),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(131,1),(133,1),(135,1),(137,1),(139,1),(141,1),(143,1),(145,1),(147,1),(149,1),(151,1),(153,1),(0,0),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1),(70,1),(71,1),(72,1),(73,1),(74,1),(75,1),(76,1)] (by decide)

private theorem case53node34 : ¬Holds A [0,2,3,5,40,44,49,50,52] := by
  exact hinted_branch hf hb (hp 27 (by decide)) (no_children A)
    [(5,23),(28,13),(31,10),(30,11),(31,10),(22,16),(39,6),(0,21),(3,17),(36,5),(44,4),(38,7),(49,2),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(28,13),(2,22),(30,11),(31,10),(2,16),(2,20),(0,21),(3,9),(36,5),(3,3),(38,7),(39,6),(0,2)] (by decide)

private theorem case53node35 : ¬Holds A [0,2,3,5,9,21,47,49,50,52] := by
  exact hinted_branch hf hb (hp 18 (by decide)) (no_children A)
    [(0,10),(19,2),(20,2),(3,7),(2,13),(5,5),(3,10),(3,23),(0,6),(5,23),(2,4),(3,3),(0,4),(44,4),(2,2),(47,2),(21,14),(0,2),(54,1),(17,3),(2,8),(9,4),(0,6),(2,4),(0,4),(2,2),(0,6),(5,23)] (by decide)

private theorem case53node36 : ¬Holds A [0,2,3,5,9,47,49,50,52] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case53node35 hf hb hp avoid) (no_children A))
    [(3,7),(2,8),(5,5),(0,10),(3,9),(0,6),(5,23),(2,4),(3,3),(0,4),(3,23),(2,2),(5,23),(9,20),(0,2),(45,3),(5,5),(9,3),(0,10),(3,3),(0,6),(0,0),(0,2)] (by decide)

private theorem case53node37 : ¬Holds A [0,2,3,5,9,12,47,49,50,52] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (no_children A)
    [(9,4),(12,3),(5,5),(0,10),(5,8),(0,6),(3,10),(2,4),(3,3),(0,4),(3,23),(2,2),(5,23),(9,20),(0,2),(45,3),(12,2),(11,2),(0,10),(3,3),(0,6),(3,10),(0,2)] (by decide)

private theorem case53node38 : ¬Holds A [0,2,3,5,12,17,18,47,49,50,52] := by
  exact hinted_branch hf hb (hp 33 (by decide)) (no_children A)
    [(3,16),(2,16),(5,14),(0,19),(5,13),(18,11),(45,3),(12,15),(3,23),(49,2),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(5,14),(5,13),(18,10),(5,13),(18,6),(3,10),(17,2),(3,23),(12,4),(13,6),(44,4),(45,3),(3,3),(17,2),(47,2),(0,2)] (by decide)

private theorem case53node39 : ¬Holds A [0,2,3,5,12,18,47,49,50,52] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case53node38 hf hb hp avoid) (no_children A))
    [(3,3),(0,4),(0,10),(2,2),(12,4),(0,0),(0,2),(3,10),(0,4),(0,10),(0,2)] (by decide)

private theorem case53node40 : ¬Holds A [0,2,3,5,47,49,50,52] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case53node36 hf hb hp avoid) (add_child (case53node37 hf hb hp avoid) (add_child (case53node39 hf hb hp avoid) (no_children A))))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(2,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case53node41 : ¬Holds A [0,2,3,5,49,50,52] := by
  exact hinted_branch hf hb (hp 48 (by decide)) (add_child (case53node34 hf hb hp avoid) (add_child (case53node40 hf hb hp avoid) (no_children A)))
    [(48,2),(1,0),(46,4),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(128,1),(130,1),(132,1),(134,1),(136,1),(138,1),(140,1),(142,1),(144,1),(46,4),(46,4),(49,2),(0,0),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1),(70,1),(71,1),(72,1)] (by decide)

private theorem case53node42 : ¬Holds A [0,2,3,5,9,11,12,25,35,51,52] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(11,2),(9,4),(9,4),(9,2),(17,5),(2,4),(3,3),(0,4),(21,5),(2,2),(11,13),(0,13),(0,2),(26,14),(3,12),(9,4),(9,2),(5,7),(2,4),(0,2)] (by decide)

private theorem case53node43 : ¬Holds A [0,2,3,5,9,11,12,51,52] := by
  exact hinted_branch hf hb (hp 15 (by decide)) (add_child (case53node42 hf hb hp avoid) (no_children A))
    [(9,4),(12,3),(11,2),(0,10),(5,8),(9,2),(3,10),(2,4),(3,3),(0,4),(0,0),(2,2),(27,13),(5,24),(0,2),(9,22),(11,2),(11,2),(0,10),(3,3),(9,2),(3,10),(0,2)] (by decide)

private theorem case53node44 : ¬Holds A [0,2,3,5,9,17,24,51,52] := by
  exact hinted_branch hf hb (hp 8 (by decide)) (no_children A)
    [(2,4),(3,3),(0,4),(11,4),(2,2),(5,5),(14,4),(0,2),(2,8),(5,2),(2,2),(5,7),(2,2)] (by decide)

private theorem case53node45 : ¬Holds A [0,2,3,5,9,51,52] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case53node43 hf hb hp avoid) (add_child (case53node44 hf hb hp avoid) (no_children A)))
    [(0,6),(0,0),(2,4),(3,3),(0,4),(3,7),(2,2),(1,0),(0,10),(0,2),(9,22),(2,4),(0,4),(2,2),(0,4),(3,7)] (by decide)

private theorem case53node46 : ¬Holds A [0,2,3,5,9,12,51,52] := by
  exact hinted_branch hf hb (hp 10 (by decide)) (add_child (case53node43 hf hb hp avoid) (no_children A))
    [(0,6),(0,0),(2,4),(3,3),(0,4),(9,4),(2,2),(0,13),(0,10),(0,2),(9,22),(2,4),(0,4),(2,2),(0,4),(9,4)] (by decide)

private theorem case53node47 : ¬Holds A [0,2,3,5,12,18,51,52] := by
  exact hinted_branch hf hb (hp 36 (by decide)) (no_children A)
    [(0,19),(18,18),(2,17),(33,10),(12,21),(41,6),(18,13),(50,2),(12,17),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(2,17),(2,17),(3,16),(28,13),(31,11),(12,7),(2,11),(12,9),(3,25),(0,27),(3,12),(12,7),(0,6),(50,2),(0,4),(2,2),(53,1),(54,1)] (by decide)

private theorem case53node48 : ¬Holds A [0,2,3,5,51,52] := by
  exact hinted_branch hf hb (hp 6 (by decide)) (add_child (case53node45 hf hb hp avoid) (add_child (case53node46 hf hb hp avoid) (add_child (case53node47 hf hb hp avoid) (no_children A))))
    [(0,4),(3,3),(2,2),(1,0),(0,6),(0,2),(2,0),(2,2),(2,2),(0,0)] (by decide)

private theorem case53node49 : ¬Holds A [0,2,3,5,52] := by
  exact hinted_branch hf hb (hp 51 (by decide)) (add_child (case53node41 hf hb hp avoid) (add_child (case53node48 hf hb hp avoid) (no_children A)))
    [(1,0),(53,1),(55,1),(57,1),(59,1),(61,1),(63,1),(65,1),(67,1),(69,1),(71,1),(73,1),(75,1),(77,1),(79,1),(81,1),(83,1),(85,1),(87,1),(89,1),(91,1),(93,1),(95,1),(97,1),(99,1),(101,1),(103,1),(105,1),(107,1),(109,1),(111,1),(113,1),(115,1),(117,1),(119,1),(121,1),(123,1),(125,1),(127,1),(129,1),(131,1),(133,1),(135,1),(137,1),(139,1),(141,1),(143,1),(145,1),(147,1),(149,1),(151,1),(153,1),(0,0),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1),(70,1),(71,1),(72,1),(73,1),(74,1),(75,1),(76,1)] (by decide)

private theorem case53node50 : ¬Holds A [0,2,3,8,9,11,12,17,52] := by
  exact hinted_branch hf hb (hp 13 (by decide)) (no_children A)
    [(11,2),(8,4),(9,4),(8,2),(3,10),(11,7),(7,2),(0,4),(2,4),(2,2),(11,7),(0,13),(0,2),(8,10),(8,4),(9,4),(7,2),(2,4),(0,10),(0,2)] (by decide)

private theorem case53node51 : ¬Holds A [0,2,3,8,9,11,12,52] := by
  exact hinted_branch hf hb (hp 7 (by decide)) (add_child (case53node50 hf hb hp avoid) (no_children A))
    [(7,2),(0,4),(2,4),(2,2),(9,4),(0,0),(0,2),(8,4),(0,4),(2,4),(0,2)] (by decide)

private theorem case53node52 : ¬Holds A [0,2,3,8,11,12,52] := by
  exact hinted_branch hf hb (hp 9 (by decide)) (add_child (case53node51 hf hb hp avoid) (no_children A))
    [(0,0),(10,2),(11,2),(0,4),(11,2),(2,2),(3,10),(8,5),(0,2),(2,26),(10,2),(3,3),(0,4),(0,2)] (by decide)

private theorem case53node53 : ¬Holds A [0,2,3,8,12,52] := by
  exact hinted_branch hf hb (hp 5 (by decide)) (add_child (case53node52 hf hb hp avoid) (no_children A))
    [(2,4),(2,2),(7,2),(0,0),(0,2),(8,3),(2,2),(0,2)] (by decide)

private theorem case53node54 : ¬Holds A [0,2,3,52] := by
  exact hinted_branch hf hb (hp 4 (by decide)) (add_child (case53node49 hf hb hp avoid) (add_child (case53node53 hf hb hp avoid) (no_children A)))
    [(2,2),(0,4),(0,4),(0,2),(1,0),(0,0),(0,4)] (by decide)

private theorem case53node55 : ¬Holds A [0,52] := by
  exact hinted_branch hf hb (hp 1 (by decide)) (add_child (case53node33 hf hb hp avoid) (add_child (case53node54 hf hb hp avoid) (no_children A)))
    [(0,0),(1,0)] (by decide)

private theorem case53node56 : ¬Holds A [0] := by
  exact hinted_branch hf hb (hp 52 (by decide)) (add_child (case53node55 hf hb hp avoid) (no_children A))
    [(0,0),(54,1),(56,1),(58,1),(60,1),(62,1),(64,1),(66,1),(68,1),(70,1),(72,1),(74,1),(76,1),(78,1),(80,1),(82,1),(84,1),(86,1),(88,1),(90,1),(92,1),(94,1),(96,1),(98,1),(100,1),(102,1),(104,1),(106,1),(108,1),(110,1),(112,1),(114,1),(116,1),(118,1),(120,1),(122,1),(124,1),(126,1),(128,1),(130,1),(132,1),(134,1),(136,1),(138,1),(140,1),(142,1),(144,1),(146,1),(148,1),(150,1),(152,1),(154,1),(156,1),(53,1),(54,1),(55,1),(56,1),(57,1),(58,1),(59,1),(60,1),(61,1),(62,1),(63,1),(64,1),(65,1),(66,1),(67,1),(68,1),(69,1),(70,1),(71,1),(72,1),(73,1),(74,1),(75,1),(76,1),(77,1),(78,1)] (by decide)

private theorem case53node57 : ¬Holds A [] := by
  exact hinted_branch hf hb (hp 0 (by decide)) (add_child (case53node56 hf hb hp avoid) (no_children A))
    [(0,0)] (by decide)

end

private theorem certified53 {A : ℕ → Prop} (hf : NoThree A) (hb : Between A (some 53))
    (hp : ∀ x<53, Protected A x) : ∃ s∈boundaryCatalog 53, ∀ x, A x ↔ x∈s := by
  by_contra h
  exact case53node57 hf hb hp (fun s hs he => h ⟨s,hs,he⟩) (by simp [Holds])

theorem lengths_48_53 {A : ℕ → Prop} {n : ℕ} (hl : 48≤n) (hu : n≤53)
    (hf : NoThree A) (hb : Between A (some n)) (hp : ∀ x<n, Protected A x) :
    ∃ s∈boundaryCatalog n, ∀ x, A x ↔ x∈s := by
  interval_cases n
  · exact certified48 hf hb hp
  · exact certified49 hf hb hp
  · exact certified50 hf hb hp
  · exact certified51 hf hb hp
  · exact certified52 hf hb hp
  · exact certified53 hf hb hp
end LTS142.Boundary
