"""Check the external manuscript's public definitions against the campaign interface."""
from pathlib import Path
import hashlib
import sys

source = Path(sys.argv[1]).read_bytes()
expected = "35a9de981b6ca7c218f86848167e3c369d37474653f966a2c716bf822ff2101e"
if hashlib.sha256(source).hexdigest() != expected:
    raise SystemExit("The input is not the pinned upstream Model.lean")
preamble = b"import Mathlib\n"
if not source.startswith(preamble):
    raise SystemExit("Unexpected imports")
bridge = """
namespace LTS142.SourceCompatibility
open Filter

theorem models_match (k N : ℕ) :
    OAI.Erdos3.extremalNumber k N = LTS142.PublishedDensity.extremalNumber k N := rfl

theorem statements_match (k : ℕ) :
    OAI.Erdos3.QuantitativeDensityBound k ↔ LTS142.PublishedDensity.QuantitativeDensityBound k := Iff.rfl

theorem source_to_lower (source : OAI.Erdos3.QuantitativeDensityTheorem)
    (k : ℕ) (hk : 1<k) :
    (fun N : ℕ => (Set.IsAPOfLengthFree.maxCard k N:ℝ)) =o[atTop] (fun N : ℕ => N/Real.log N) :=
  LTS142.PublishedDensity.all_lower source k hk

theorem source_to_joint (source : OAI.Erdos3.QuantitativeDensityTheorem)
    (j : ℕ) (hj : 3≤j) (p K H : ℕ) :
    ∃ X≥H, K*(LTS142.Gap.adjacentExceptions j p X).card≤X :=
  LTS142.PublishedDensity.adjacent_from_manuscript source j hj p K H

end LTS142.SourceCompatibility
"""
Path(sys.argv[2]).write_bytes(b"import PublishedComparisons\n" + source[len(preamble):] + bridge.encode())
