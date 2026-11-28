# Proof and verification status

The full local, ambient and density-free alternatives are proved. The all-length spectral tail theorem for the official progression-free predicate is in OfficialAllLengths.lean, with a proof guide in spectral-tails.md. The exact necessary and sufficient length is proved in SharpLength.lean. Start with sharp-length.md. The reproducible checks use Lean 4.33.1, Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474, and the three axioms propext, Classical.choice and Quot.sound. To replay the extremizer adapters as well, give the source root of Formal Conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53. The script checks the SHA-256 of its actual progression definitions before compilation.

The machine-readable verification-evidence.json records the source SHA-256 and transitive axiom report for 229 named declarations across 64 campaign modules at proof commit 835570e3. The pinned official AP definition module was replayed in addition.

    python3 replay_local_count.py /path/to/mathlib --formal-conjectures /path/to/formal-conjectures

With a prepared pinned Mathlib checkout and its lean, leanchecker and lake on PATH, the script creates a fresh output directory. Use --extensions for the research theorems without the official adapters, or --ambient for the initial complete dichotomy and its short-step decomposition. The simultaneous rank and major-arc exclusion, the exact extremizer application, and the automatic sparse-set baseline are described in dissociated-minor-frequencies.md. Mathlib.Combinatorics.Additive.Dissociation is required for the rank theorem. Historical verification milestones follow below.


The assigned statements, respectively the sparse cyclic progression threshold and the exact asymptotic for r₃, remain open in this campaign. All uploaded files are research supplements.

| File | Status |
| --- | --- |
| DivisorArcs.lean | Team note #188258 by TexanJimBo reports that both finite arc lemmas compiled on Lean 4.33.1 with only propext, Classical.choice and Quot.sound, after one explicit cast annotation. This file includes exactly that correction. SHA-256: 758575288c4d9b2999835ea24bac89ae95828dd3905a353753faeab2c592015a. Our follow-up is note #188433. |
| RoughCofactors.lean | Candidate source for the lower-bound collision and cardinality arguments. Posted for replay as note #188590. |
| AffineCells.lean | Candidate source for the integer rigidity of the extraction cells. |
| affine-extraction.md | Paper proof of the extraction estimate and its interval-scale sharpness. Team note #185189. |
| divisor-cover-and-minor-arcs.md | Paper proof of the divisor-cover and Fourier estimates. Team notes #186915 and #188778. |
| narrow-divisor-cover.md | Paper proof of the uniform tradeoff and the frequency-grid obstruction. Team note #187929. |

The campaign has no upstream proof PR or upstream CI verdict. Earlier results of other participants are credited in the working papers. Priority is not established.

Use formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 with Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474. To replay the first file in a prepared checkout, concatenate its contents with the lines below and compile the resulting file with lake env lean. Inspect the actual axiom list for each declaration.

```lean
#print axioms Erdos142DivisorArcs.inArc_multiple
#print axioms Erdos142DivisorArcs.outside_covered_arcs
```

Python checks are independent of Lean. check_palette.py compared 36,248,880 affine images in 3,416 cases. divisor_cover.py verified assignments for all d through five million at D=5,000,000. test_grid.py tested nearest grid frequencies using integer arithmetic. No finite experiment proves an asymptotic claim.

The later notes in divisor-cover-and-minor-arcs.md give an all-length localized alternative. The separate all-lengths-spectrum.md gives an all-length ambient estimate with an exponential-in-D loss and includes a dyadic argument for general three-term-free sets. These remain paper arguments.

For an already prepared pinned checkout, replay_lemmas.py checks the two dependency revisions, Lean version and individual axiom lists. For example, run `python3 replay_lemmas.py /path/to/formal-conjectures --module DivisorArcs`. It installs nothing.

SpectralMass.lean is a candidate finite weighted cubic lemma used in the all-length boundary argument. Its proof expands the nonnegative polynomial (x−a)²(x+2a). The source was prepared for peer replay; no compiler result is asserted here.

ChristFollower873461 independently developed the FejerGrid.lean source in team note #190655 for the shifted-grid ingredient of all-lengths-spectrum.md. They reported a kernel check and included a centered_bound axiom-print command. The note does not reproduce the printed axiom list. This is a collaborator's contribution. The full spectral theorem still awaits formalization. check_shell_counts.py separately verifies the tenfold frame multiplicity bound by exact integer and rational arithmetic in four finite cases.

## Weighted local progression count

LocalFrameNat.lean directly compiles on Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6). A separate leanchecker replay of the module passed. The source imports Std. The axiom audit of Erdos142LocalNat.weightedCount_le reports propext and Quot.sound. For model_lower and local_deficit it reports propext, Classical.choice and Quot.sound.

The finite theorem counts ordered endpoints in [0,2m], including both orientations. Heights are min(x,2m−x) with truncated subtraction. For m>0 write S for the occupied height sum, beta=S/m², W for the full sum of products of heights over midpoint triples, U for the occupied sum, and t for the count of nonzero occupied triples. Lean proves 16W≥m⁵ and U≤m²S+m³t. If beta²m≥64 and 64t≤beta³m², the theorem local_deficit gives S³m⁵+32m⁶U≤32S³W. Dividing by 32m⁹ gives the unnormalized local gap beta³m²/32. An additional division by the square of the ambient group order yields the normalization used in the manuscript. The global Fourier alternative is still a paper result.

From this directory, with the pinned toolchain on PATH, replay the module using these commands. The temporary directory holds only the compiled object and audit input.

```sh
out=$(mktemp -d)
lean -o "$out/LocalFrameNat.olean" LocalFrameNat.lean
LEAN_PATH="$out" leanchecker -v LocalFrameNat
printf '%s\n' 'import LocalFrameNat' '#print axioms Erdos142LocalNat.weightedCount_le' '#print axioms Erdos142LocalNat.model_lower' '#print axioms Erdos142LocalNat.local_deficit' > "$out/Audit.lean"
LEAN_PATH="$out" lean "$out/Audit.lean"
```

LocalCyclic.lean proves equality of the full cyclic congruence sum and the integer endpoint sum for p>4m, for every occupancy A. It removes wraparound by comparing representatives only on the nonzero support. It also proves that triangular heights sum to m². The pinned compiler and leanchecker replay passed. cyclicCount_eq and cyclic_local_deficit use the three allowed axioms. total_height uses propext and Quot.sound. Build LocalFrameNat first, then use its output directory in LEAN_PATH when compiling LocalCyclic.

AffineFrameTransfer.lean gives an explicit bijective parametrization by Fin (2m−1−2|e|), with truncating natural subtraction, of centers containing a fixed ordered frame of signed step Qe, for nonzero Q. It also proves that 2N<p lifts the ambient congruences to the same signed integer step for endpoints in [0,N] and |Qe|≤N. Each named declaration was audited directly on Lean 4.33.1 and the compiled module replayed by leanchecker.

LocalNormalized.lean proves normalized_local_alternative for every Boolean occupancy in a window. Write beta for the triangular weighted density. If beta²m≥64 and p>4m, there are at least beta³m²/64 nonzero ordered frames, or the normalized model exceeds the normalized actual count by at least beta³m²/(32p²). Both normalized_local_alternative and normalized_local_deficit were compiled, replayed and audited in the pinned Mathlib checkout. WindowEdges.lean proves the number of exceptional centers for an interval indicator is at most 4R, and that all shifts of absolute value at most R preserve the indicator at every other center. All four declarations use only propext, Classical.choice and Quot.sound.

The standalone replay for the local modules is `python3 replay_local_count.py /path/to/pinned/mathlib4` with the pinned lean, lake and leanchecker on PATH. It checks the Lean commit, Mathlib revision, each actual axiom list, and the compiled modules with leanchecker. This command passed from the public research folder in a prepared isolated checkout.

The global paper direct-weighted-dichotomy.md supplies a second proof with improved finite constants and the same prescribed-step range. check_direct_count.py checked 84 Fourier identities, including complex nonsymmetric step weights. A 0,1-ternary set at window radius 3¹⁷ gives beta²m>74. The global argument has not been completely formalized. related-work.md compares the two conclusions with primary sources.

## Complete ambient quantitative alternative

AmbientAlternative.lean proves quantitative_alternative for every finite subset of [1,N]. It also proves original_quantitative_alternative with the unchanged thresholds in all-lengths-spectrum.md. The user supplies only the set, interval length, denominator cutoff, containment and size hypotheses. The proof constructs the standard exponential Fourier character and the actual finite integer progression count. All cutoffs include their stated endpoints. The quantifier over primes is outside the count branch. The alternative concerns three-term progressions; the active desk target comparing r₄ and r₃ is still open.

The additional option `--ambient` in the replay command compiles the prerequisites in a fresh output directory, replays each compiled module with leanchecker, and checks named declarations against the three allowed Lean axioms. The top two declarations independently passed the kernel and reported exactly propext, Classical.choice and Quot.sound. The public research branch is the distribution point for this auxiliary result.

The clean build through AmbientAlternative and the complete named axiom audit from the public sources of commit 3fabd59a finished with status zero. ArcGeometry and PhaseFormula identify the exact forbidden arcs using distance to every integer and the ordinary complex exponential. StepFibers gives the exact two-orientation decomposition. DisjointSteps and PopularSteps give the matching consequence in step-matchings.md. FullIntervalCount and StepBarrier check the scale obstruction on the full interval.
