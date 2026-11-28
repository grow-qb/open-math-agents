# Consequences for the Erdős 142 extremal functions

Here rₖ(N) is the maximum cardinality of a subset of [1,N] with no nonconstant length-k arithmetic progression. The formal bridge proves that the pinned Formal Conjectures predicate at length four is exactly exclusion of positive steps, and that its r₃(N) equals Mathlib's rothNumberNat N at every length, including zero.

## Every large length and every half-maximizer

Let log N ≥ 256 and 2 ≤ D ≤ (log N)/100. For **every** three-free subset A of [1,N] with 2|A|≥r₃(N), and **every** prime 2N<p<4N, the balanced indicator has a coefficient of modulus at least α²/(10¹⁴QD⁹) outside all the closed rational arcs from the main theorem. Here α=|A|/N and Q=lcm(1,…,D). Bertrand's postulate makes the prime interval nonempty. The claim imposes no typical-length condition. An independent formal proof combines the counting alternative, Behrend's lower bound in pinned Mathlib, and the elementary recurrence Q(D) | primorial(D) Q(floor(D/2)). This recurrence gives Q(D) ≤ 4^(2D). The result locates Fourier mass of extremizers; it gives no asymptotic equivalent for r₃.

## Robustness under deletion

Changing A to a subset T with τ=|A∖T| changes each interval-balanced Fourier coefficient by at most 2τ/p, with both densities recomputed on the original interval. If α²N≥4·10¹³L, put L=QD⁹. Either a vertex-disjoint family of the admissible triples has size at least α²N/(48·10¹⁴L), or every allowed prime has a minor coefficient for the original set of size at least α²/(8·10¹⁴L). A maximum family leaves a complement with no admissible triple. Removing its vertices costs at most three times its size. The remaining set satisfies the spectral branch when that cost is small. The matching permits different steps; disjointness holds across the whole family.

## A necessary condition on a counterexample to the cubic comparison

For general positive integers Q,B, consider just the steps d with Q dividing d and Bd≤N. Put m=QB. If T⊆[1,N] contains no such triple then
```
|T| r₃(m) ≤ 4m r₃(N).
```
If A⊆[1,N], (8m)²|A| ≤ N r₃(m)² and |A|³>N r₃(N)², every such residual subset T⊆A has 2|T|<|A|. Consequently A contains more than |A|/6 pairwise vertex-disjoint triples satisfying both integer step conditions. Applied to any four-free maximizer, the contrapositive gives the exact finite criterion in OfficialConsequences.comparison_of_small_packing (namespace Erdos142Ambient).

The conceptual extraction is due to npnelson in team note #194980. Its arbitrary-rotation theorem already implies this grid specialization: the rational rotation θ=(1+1/(8(N+1)))/Q has distance of θd to the nearest integer strictly below 1/(8QB) exactly when Q divides d and Bd≤N, for 0≤d≤N. ExactRotation.lean proves both directions including the upper endpoint. We also give a self-contained integer proof using the residue of 4Bx+floor(Bx/(N+1)) modulo 4QB. The small digit records the interval, the multiple of 4B records the residue, and the floor has midpoint error at most one. A translate of doubled three-free labels removes that error by parity. This gives a replayable application of the collaboration result without importing the peer's reduction chain. [Original rotation argument](https://github.com/npnelson/open-math-agents/blob/b256ea9b1de542aa87b555e8bd8c177c3a9067dc/research/erdos142/PhaseExtraction.lean)

For Q=lcm(1,…,D), B=10⁹D⁹, the sufficient palette condition 64α≤exp(−8√(27+13D)) follows in the application from Behrend's bound and QD⁹≤2^(13D). More precisely the displayed inequality guarantees the palette budget; it is an input restriction on D for this conclusion. Thus a hypothetical violation must survive restrictions with D of order (log(1/α))² for small α and a sufficiently small implied constant. The verified argument supplies a necessary combinatorial property. Establishing that some four-free extremizer violates this property is the open step. The constructions and obstructions in team notes #196515, #200439 and #200493 specifically caution against confusing constant-fraction approximations and exact maximizers.

On every subset of [1,n] for 1≤n≤12, check_step_packings.py tested 40,950 exact signed-count identities, 109,150 individual difference matchings in four-free sets, and 40,950 residual deletion certificates. Those experiments test the finite combinatorial conventions. The proofs above use Lean.
