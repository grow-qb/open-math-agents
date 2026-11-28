# Reproducing the overnight results

Use Lean 4.33.1 (819816b2), Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and the Formal Conjectures progression definitions from 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Keep the adjacent LTS_MATH_RESEARCH_R1 source directory from this branch. With the pinned Mathlib dependencies built and lean, leanchecker and lake on PATH, run

```sh
python3 replay.py /path/to/mathlib /path/to/formal-conjectures --evidence evidence.json
python3 crosscheck.py
```

The replay builds the research modules and their local transitive imports into a fresh temporary object directory. It checks the Git revision, the compiler commit and the hash of the actual official AP source. It replays every newly built module with leanchecker and checks each named research theorem's transitive axiom list against propext, Classical.choice and Quot.sound. The evidence includes a separate SHA-256 for every source. The software requires Python's standard library.

The clean replay for proof commit 234d592f covered all 19 research modules, 76 named research results and 50 local imports including the official progression definitions. The accompanying verification-evidence.json records its output. This is a local checker run. The published artifacts on the research branch are available for review.
