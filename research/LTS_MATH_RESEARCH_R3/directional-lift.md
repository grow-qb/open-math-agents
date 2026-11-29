# Short midpoint witnesses in all unit directions simultaneously

Let E be a cyclic four-progression-free set of a points in the group of order Q, a>0. Write T=128(1+floor(Q/a))(1+floor(sqrt(floor(log₂ Q)))). There is a positive P bounded by (2T)² times 2 to the power 138 floor(sqrt(floor(log₂(2T))))+1227, and a periodic set A of period PQ with the following properties.

* Every four-term arithmetic progression in A has step divisible by PQ.
* For each center x and each s invertible modulo P, a positive h<P satisfies x−hs,x+hs in A. The same A works for every choice of x and s.
* Each occupied low residue modulo P supports exactly a elements per period. At least T² low residues are occupied. The density in the period is at least (a/Q) T²/P.
* One can take Q=2N+1 and a exactly equal to the official r₄(N).

## Proof

The two branches in the crossed digit construction may carry different prescribed colors. Use 2T colors. For each target 2x, require a left color i<T and a right color T+j with j<T. These T² ordered pairs are vertex-disjoint modulo P. At a fixed target, one endpoint determines its partner, so a shared endpoint forces equality of both colors. The two color ranges are disjoint. Multiplication by any unit s modulo P parametrizes the pairs by positive integers h<P.

In each low fiber translate E by an independently and uniformly chosen high shift. The low support forces every four-progression to have step divisible by P. The constant low fiber then forces the quotient step to vanish modulo Q. Each of the T² disjoint endpoint trials succeeds with probability (a/Q)², even when the high digits include carries. A fixed center and direction fail with probability (1−(a/Q)²) to the power T². The union bound pays at most (PQ)². DirectionBudget proves the strict inequality integrally. DisjointTrials proves the independent product count by an explicit involution on finite assignments.

DirectionalConstruction proves the stated estimates and embeds a genuine interval optimizer into the cyclic high group. AllDirections gives the exact mass. Periodicity extends the representative statement to all integers.

This is an obstruction to methods requiring some unit direction with a center lacking short symmetric neighbours in every four-free cyclic set. The period is composite. The statement does not transfer automatically to prime-order windows or to an exactly maximum four-free set. The comparison of the true r₃ and r₄ still requires an additional estimate.

Related team work on centered extraction is recorded in #222246. Team #237677 and #240602 study different tests using vacancies after three occupied terms and small residue slices. The exact signed endpoints and the unit-direction quantifier distinguish the present construction. No priority claim is made.
