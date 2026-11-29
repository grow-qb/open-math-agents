# Two adjacent intervals and the historical ratio

Place two intervals of length \(M\) next to each other. Call their union \(S\) locally saturated when each half is an inclusion-maximal \(k\)-term-progression-free set in its own interval. Any \(k\)-progression in \(S\) then crosses the midpoint. Write \(\nu(S)\) for the maximum number of vertex-disjoint such progressions. Define
\[
 D_k(M)=2r_k(M)-r_k(2M),\qquad
 C_k(M)=\min_{S\ \mathrm{locally\ saturated}}
        \{2r_k(M)-|S|+\nu(S)\}.
\]
For all \(k\ge2,M\ge1\),
\[
 C_k(M)\le D_k(M)\le k C_k(M).
\]
Replacing \(\nu(S)\) by the minimum number of vertices meeting all crossing progressions makes the minimum **exactly** \(D_k(M)\). Local saturation means maximal under inclusion. Demanding maximum cardinality for both halves changes the matching problem in an explicit 26-point example below. [Packing estimates](MixedProgressionPacking.lean) · [Saturation and crossing](TwoBlockCover.lean) · [Matching costs](SaturatedPackingCost.lean) · [Exact transversal](ExactCrossingCover.lean)

**Proof.** A maximal disjoint family of progressions in \(S\) covers every progression by the union of its vertices. Removing at most \(k\nu(S)\) vertices thus leaves a globally free set. In the opposite direction extend a global optimizer \(A\) on the doubled interval until both halves are locally saturated, allowing mixed progressions during extension. Every disjoint crossing uses a different point of \(S\setminus A\). Hence \(\nu(S)\le|S|-|A|\); the added points cancel against the reduced deficit of the two local sizes. The same added set is an admissible transversal. The matching-cover bound is standard for uniform hypergraphs. The application here is the comparison across two progression lengths.

**One pair of quantities for two open comparisons.** Define
\[
 P_k(m)=1+\sum_{j<m}\frac{2^j C_k(2^j)}{r_k(2^j)^2}.
\]
For all \(m\), \(P_k(m)\le2 I_{k,m}\) and \(I_{k,m}\le kP_k(m)\), where \(I_{k,m}=2^m/r_k(2^m)\). Consequently the historical \(r_3=o(r_4)\) is equivalent to \(P_4=o(P_3)\). The global cubic \(r_4^3=O(Nr_3^2)\) is equivalent to \(P_3^2=O(P_4^3)\). These two equivalences use only the pinned local kernel and official extremal functions. They require no quantitative density result. The open task becomes comparing crossing matchings and local size penalties for the two progression lengths. [Historical ratio](CrossingCostComparison.lean) · [Cubic comparison](CubicPackingComparison.lean)

**Finite obstruction to insisting on maximum halves.** At \(M=13,k=3\), the maximum size in one half is seven. There are six maximizers and hence 36 ordered pairs. The smallest crossing matching number among these pairs is four. In one-based coordinates, take the locally saturated left half \(\{1,2,4,8,9,11\}\) and the right half \(13+\{1,3,4,6,10,12,13\}\). Its size penalty is one and its largest crossing matching has size two. Its cost is three. Thus restricting to maximum halves would discard a better configuration. These finite numbers were obtained by exact integer enumeration. A second implementation using vertex branching checks all 36 pairs, this witness, and the full cost table independently through \(M=8\) for both \(k\). The first implementation computes both lengths through \(M=14\); the table is outside the Lean kernel. [Census](packing_census.py) · [Independent check](check_packing_census.py) · [Table](packing-census.tsv)

**Opposite losses on consecutive dyadic scales.** At half-length 4 the minimum matching cost is positive for triples and zero for quadruples. At half-length 8 it is zero for triples and positive for quadruples. Thus neither pointwise domination by any fixed multiple holds at every dyadic scale. The statement and its finite cardinality certificates were checked in the Lean kernel. [Verified obstruction](OppositeDyadicLosses.lean)
