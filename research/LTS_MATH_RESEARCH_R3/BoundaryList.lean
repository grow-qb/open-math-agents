import HintedBoundary

namespace LTS142.Boundary

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

/-- All entries are zero-based. Reflections are listed separately. -/
def boundaryCatalog : ℕ → List (List ℕ)
  | 1 => [[0]]
  | 2 => [[0,1]]
  | 4 => [[0,1,3],[0,2,3]]
  | 5 => [[0,1,3,4]]
  | 6 => [[0,2,3,5]]
  | 11 => [[0,1,3,7,9,10]]
  | 13 => [[0,1,3,7,9,10,12],[0,2,3,5,9,11,12]]
  | 14 => [[0,1,3,4,9,10,12,13]]
  | 15 => [[0,2,3,5,9,11,12,14]]
  | 42 => [[0,2,3,5,9,11,12,14,27,29,30,32,36,38,39,41]]
  | _ => []

theorem catalog_count : (List.range 54).foldl (fun a n => a+(boundaryCatalog n).length) 0=12 := by decide

end LTS142.Boundary
