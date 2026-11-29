# Direct additive separation of the true interval extrema

For positive N, r₄(N)>r₃(N) at N=3 and at every N≥6. The exceptional lengths 1,2,4,5 have equal maxima, respectively 1,2,3,4. For any fixed G, the lengths satisfying r₄(N)<r₃(N)+G have upper Banach density zero. The latter means the exceptional proportion tends to zero in long intervals uniformly in their starting point. These are statements about the actual extremal functions. Neither proves r₄/r₃ tends to infinity or the assigned relative density upper bound.

## A uniform boundary certificate

Use coordinates 0 through N−1. Call x protected if x is occupied or there is a nonzero signed d with x−d,x+d,x+2d all occupied and nonnegative. In a three-free set, inserting a missing x can create a four-term progression precisely when x is protected. If the new point were an endpoint, the three old consecutive terms would contradict three-freeness.

No three-free subset of the nonnegative integers protects every x from 0 through 53. A 157-state positive implication certificate proves this. Start with no forced points. At each state impose protection at a specified x. Every permitted response forces an explicit three-progression or a previously rejected state. No hypothesis about the unseen tail is needed. Every other point relevant to an x≤53 lies at most at 159. HintedBoundary proves the inference rule and checks each leaf's arithmetic witness inside Lean. The index 53 is sharp for this one-sided test, according to a finite satisfying example at 52.

In a nonempty finite interval there are exactly 12 three-free sets that are inclusion-maximal for four-freeness, counting reflected sets separately. The lengths are 1,2,4,5,6,11,13,14,15,42; lengths 4 and 13 have two examples each. At length 42 the unique set in one-based coordinates is {1,3,4,6,10,12,13,15,28,30,31,33,37,39,40,42}. For the other lengths consult maximal-three-four.jsonl. BoundaryClassification and BoundaryMaximality prove all exclusions and all positive examples. At each possible exceptional length ≥6, an explicit larger four-free set rules out equality of the global maxima. CompleteStrictGap proves the comparison with the pinned official definitions.

## Arbitrarily large additive gaps outside a uniformly sparse exception

If B is any k-free subset of an interval of length M, put its translate beyond 2L. Any (k+1)-free prefix inside [1,L] can be adjoined. In a mixed progression with just one prefix point the last k points would be in B. With at least two prefix points its step is at most L, too short to cross the gap. Thus rₖ₊₁(2L+M)≥rₖ₊₁(L)+rₖ(M).

For k=3 define b to be the number of exceptional lengths in [a,a+X), with threshold G. For all positive L and integers B≥0 satisfying G+B≤r₄(L)+1, the uniform estimate is

    B b ≤ B(2L+1) + 2L r₃(X+2L).

An exception beyond the initial 2L+1 positions requires an increase of at least B in a sliding window of width 2L for r₃. Summing the increases telescopes, and subadditivity bounds the change over every translated interval by the actual Roth number at its length. Fix L with r₄(L)≥G and use Roth's theorem. This proves the upper Banach density assertion unconditionally in the pinned Lean environment. The formal result imports the Mathlib proof of Roth's theorem. The complete solution of the historical asymptotic ratio would require a multiplicative separation.

## Independent counting for team test #244751

For all 15,221 genuine four-free maximizers at N≤74, energy_profiles.py counts E both by equal sums and equal differences. It uses the independently certified maximum three-free subset size β on the public branch. The largest E/(|A|β²) is 19/12 at N=3; for the unique optimizer at 54 the ratio is 1935/1372. Independently, energy_exhaustive.cpp checks all 17,266,615 nonempty four-free subsets of [1,28] and gives the same maximum. The suggested universal inequality remains open. The tested inequality and the 19/12 example were proposed by test27818 in #244751. The code and exact rational tables are included.

Fox and Pohoata studied the number of shorter progressions in long-progression-free sets. Csajbók and Nagy studied complete three-free sets and saturation in abelian groups. These settings differ from four-saturation of a three-free interval set. We make no claim of priority for the strict inequality or the graft argument. [Fox and Pohoata](https://arxiv.org/abs/1908.09905) · [Csajbók and Nagy](https://arxiv.org/abs/2401.06283)
