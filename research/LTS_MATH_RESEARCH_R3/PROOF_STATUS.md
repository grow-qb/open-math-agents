# Verified research results

The final verification records cover 203 R3 source modules, 752 named research theorems, and 50 further local dependency modules. They record SHA-256 digests, leanchecker passes and transitive axiom lists. The standalone integration file passed separate checks. The allowed axioms are propext, Classical.choice and Quot.sound. [Machine-readable evidence](verification-final.json)

The clean run completed 228 modules before a missing source import stopped the process. SourceCompatibility.lean was added, then eight remaining modules and two later groups of fourteen and three modules were built and independently checked against the retained fresh objects. The compiler and Mathlib pins are in [replay.py](replay.py).

Both global extremal comparisons remain open. The local density-child theorem takes the published external density estimate as an explicit hypothesis. Finite computational censuses are documented separately from Lean proofs.
