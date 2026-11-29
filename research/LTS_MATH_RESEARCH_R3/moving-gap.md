# The additive gap at a moving Roth scale

Write rₖ(X) for the official interval maximum and b(G,a,X) for the number of integers n in [a,a+X) with r₄(n)<r₃(n)+G. Set R=⌊X/r₃(2X)⌋ and s=⌊log₂(R)/1024⌋, using the natural-number logarithm. For every X>0 with s≥16 and every a,

    2ˢ b(2^(s²),a,X) ≤ X.

In particular, for any fixed integers m,J≥1, from some X onward every translated interval satisfies J b(Rᵐ,a,X)≤X. Mathlib’s qualitative Roth theorem shows R→∞. Both statements are unconditional in the pinned Lean environment.

The finite estimate first allows any s≥16 satisfying 2^(4s²)≤X and 2^(17s)r₃(2X)≤X. Graft a four-free prefix of length L=2^(2s²) onto a three-free suffix, apply the sliding increment inequality to the actual extrema and bound r₄(L) below by L/2^(12s). A dyadic Behrend bound proves the first scale condition for the adaptive choice of s. This yields a gap exponential in the square of the logarithm of the true inverse Roth density, outside a uniformly vanishing fraction of lengths.

Raghavan’s interval upper bound has an explicit consequence. For each fixed 0<η<1/6 and all sufficiently large X, a proportion at least 1−exp(−cη(log X)^(1/6−η)) of every length-X window has additive gap at least exp(cη(log X)^(1/3−2η)), for a positive constant cη. This consequence combines the local proof with an external preprint theorem. The Lean development checks the estimate in terms of R. The multiplicative Erdős comparison remains open. [Raghavan, Theorem 1.4](https://arxiv.org/abs/2603.27045)

The pointwise boundary constant from the preceding report is sharp. A 25-element three-free set protects every coordinate from 0 through 52 against a four-free one-point addition. For every three-free subset of the nonnegative integers there is an available coordinate at most 53. Both assertions and the explicit witness were checked by the Lean kernel and leanchecker. See SharpBoundary.lean.
