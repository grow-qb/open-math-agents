# A local structural difference between three-free and four-free sets

Write ρₖ(N) for the least positive integer B for which some k-free subset A of [1,N] realizes every integer x with B≤x≤N−B as x=(a+b)/2 with a,b in A and 0<x−a=b−x<B. All targets in that range are included, independently of membership in A. With r₄ the official interval maximum, the following hold.

* N<4ρ₃(N).
* For every fixed integer t≥1, eventually ρ₄(N)ᵗ≤N.
* For every N≥1,
  ```
  N < (r₄(N)+2)ρ₄(N),
  ρ₄(N) r₄(N)^13 ≤ [40N(1+⌊log₂(N+1)⌋)]^13.
  ```

The radius distinguishes three-free sets from four-free sets at a qualitative level. In the four-free case it also tracks the reciprocal of the actual extremal density up to a fixed power and a logarithmic factor. These comparisons leave the ratio of the two *cardinalities* unresolved.

The three-free bound follows because no covered interior midpoint can itself be selected. If N≥4B, covering 2B selects a point in that very interior. For the four-free lower estimate use the midpoints B,2B,…,(⌊N/B⌋−1)B. Their lower neighbors belong to disjoint B-intervals. For subpower radii apply the previously proved local restricted basis construction.

For the reverse estimate let E be an actual four-free optimizer of size r=r₄(N). Some translate of E hits at least |U|r/(2N+1) members of any uncovered U⊆[0,N]. Indeed summing the intersections over the 2N+1 possible shifts counts |U|r pairs. Greedily take this translate at each step. A batch of 1+⌊(2N+1)/r⌋ steps at least halves the uncovered population: if it stayed above half, every step would remove at least half the starting population divided by the batch length. After 1+⌊log₂(N+1)⌋ batches the interval is covered. Write C for the resulting number of shifts.

For each shift t and residue h in [0,4] use the upper set of all z within one unit of 5u+h, where u belongs to E+t. Any four-progression in this upper set projects to a four-progression in E+t. The error in each second difference has absolute value at most four and the projected differences are multiples of five. With a fixed projected coordinate, the three-point fiber itself contains no four-progression. Every high center and its two neighbors are therefore covered together by some layer from among 5C colors. The colored modular construction now works with low period 6241^(1+⌊log₂(5C)⌋). Since 6241≤2^13 and C r≤4N(1+⌊log₂(N+1)⌋), this proves the upper comparison.

GreedyShiftCover, ExtremalShiftLayers and RadiusComparison compile with the locked Lean and Mathlib and pass leanchecker and per-theorem transitive axiom inspection. No scientific priority is claimed for the greedy translate bound or for the new extremal radius.
