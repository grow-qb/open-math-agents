# The squared inverse density controls local midpoint coverage

Fix k≥4. Let r=rₖ(N) be the official interval maximum and let ρ=ρₖ(N) be the least B>0 for which one k-free subset of [1,N] represents every interior midpoint B≤x≤N−B with symmetric neighbors at positive distance <B. Define

    l = 1+⌊log₂(N+1)⌋,   T = 5l(1+⌊(2N+1)/r⌋).
    F(t) = 2^[138⌊√⌊log₂ t⌋⌋+1227].

For N≥1 the Lean kernel verifies ρ≤T²F(T) and ρ r²≤(20Nl)²F(T). For all sufficiently large N it also verifies N²≤36ρ r². Thus the upper and lower comparisons have the same leading power of the reciprocal *actual* extremal density, apart from the logarithmic covering cost and the subpower factor F. These estimates apply to every fixed forbidden progression length k≥4. The previously reported upper exponent was 13 and applied to k=4.

For a more direct comparison put D=⌊N/r⌋, L=⌊log₂ D⌋, H=⌊log₂ l⌋, and B=L+H+7. The auditable dyadic estimates are

    2L−6 ≤ ⌊log₂ ρ⌋ ≤ 2B+138⌊√B⌋+1227.

The lower inequality holds eventually; the upper holds for each N≥1. Consequently the ratio of the two logarithms tends to 2 whenever H=o(L) and L tends to infinity. The known quasipolynomial Szemerédi bound implies this hypothesis for each fixed k. This last use of the external September 2026 theorem is a mathematical corollary across two different Lean toolchains. The proofs here independently verify the finite inequalities and the limiting dyadic ratio on the event's pinned toolchain. RadiusLimit proves that if for every integer m eventually l^m rₖ(N)≤N, the ratio ⌊log₂ρₖ(N)⌋/⌊log₂⌊N/rₖ(N)⌋⌋ tends to 2. Its core log_radius_limit accepts an even weaker relative dyadic hypothesis. The only external step is establishing this density input itself. They leave the densities for different k to be compared. [External quantitative theorem and source](https://github.com/openai/math/tree/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026)

## Packing lower bound

Split into disjoint blocks of 3B points for a feasible radius B. Each complete block contains B consecutive centers whose representing endpoints lie in that block. Distinct centers give distinct sums. If a block contains s selected points it follows that s²≥B. Provided 6B≤N, the complete blocks cover at least half of the interval's length. Summing their minimum occupancies gives N²≤36B|A|². The subpower four-free construction also works for k≥4, so the condition on B holds eventually for the least radius.

## Achieving almost quadratically many residues per color budget

The construction produces T disjoint complete restricted sum bases in one cyclic four-free set of period at most T²F(T). Counting possible pairs in a single color already forces a period of order at least T². The construction uses a two-digit grid whose label switches positions between the two types of summand.

Use a cyclic base Q with K buffered four-free masks, meaning that for every integer x at least one mask contains its entire three-point neighborhood modulo Q. Some mask E contains at least Q/K residues. Enumerate its distinct residues e as output colors. A low prefix of period P supplies two different types with any *common* auxiliary label (s₀,s₁), where 0≤s₀,s₁<K. This follows by composing the mixed seed modulo 79 with the earlier colored complete bases. The prefix has period bounded by a fixed power of K.

Above the prefix take two base-Q digits. For type zero take e as the low digit and require the high digit to belong to mask s₁. For type one take e as the high digit and require the low digit to belong to mask s₀. A four-progression in the union forces equal prefix residues. Hence its type and both auxiliary masks are fixed. Rigidity first in the low grid digit and then in the high digit forces zero step modulo PQ².

Here is the coverage check, including both carries. For a target t and a requested e set S=⌊t/P⌋. Choose masks s₀ and s₁ buffering S−e and ⌊(S−e)/Q⌋−e respectively. Take a pair of lower residues with those labels. After subtracting the two lower residues from t and dividing by P the upper target τ equals S or S−1. Put

    w = (τ−e) mod Q,   v = ⌊(τ−e)/Q⌋−e.
    z₀ = e + Qv,       z₁ = w + Qe.

Then z₀+z₁=τ. The two buffered masks still accept both complementary digits, and both summands have output color e. The different prefix types ensure distinct residues.

For parameter n use Q=20(2·2ⁿ)ⁿ. A bounded sphere coloring provides K≤2^(4n+9) masks after cyclic extension across four adjacent sectors. Every progression in a single repeated bounded mask lifts to an ordinary one, because two times its support diameter is less than the period. The prefix costs only 79·6241^(8n+18). Taking n=8+⌊√⌊log₂ T⌋⌋ gives at least T output colors and the stated period. All parameters and rounding are explicit.

Finally, cover [0,N] by O((N/r)log N) translates of an actual k-free maximizer using the earlier greedy lemma. Lifting each translate modulo 5 supplies the three-neighbor buffers for the high coordinates. Any k-progression for k≥4 has its first four low residues equal, so the residual step reduces to a k-progression inside the translated maximizer. Attaching the almost-square palette gives the asserted upper bound.

The unrestricted study of thin order-two bases, cyclic difference bases and the growth of sumsets of progression-free sets supplies relevant context. The additional ingredients used here are disjoint complete restricted bases inside one cyclic four-free support and simultaneous localization for every midpoint. No priority claim is made. [Schoen on progression-free sumsets](https://doi.org/10.1007/s11139-025-01157-9) · [Banakh and Gavrylkiv on cyclic difference bases](https://arxiv.org/abs/1702.02631)

RadiusPacking through DyadicRadius each passed Lean, independent leanchecker and transitive per-theorem axiom inspection. The extremal function and progression predicates are the pinned definitions used by the event.
