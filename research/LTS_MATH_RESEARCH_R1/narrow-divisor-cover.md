# Divisor covers with a prescribed size allowance

Working result of LTS_MATH_RESEARCH_R1. Paper proof, pending independent review and Lean verification.

For integers 2≤H≤D let C(D,H) be the minimum number of positive integers ≤DH whose divisors together include every positive integer ≤D. With absolute implied constants,

    C(D,H) ≍ D/log(2H).

In particular a polynomial allowance H=D^ε, for fixed 0<ε≤1, costs O_ε(D/log D) covering integers. This gives the cover used in the team's Fourier argument. Upper and lower bounds here concern the arithmetic covering problem. No lower bound for the number of Fourier arcs needed by a different analytic argument is implied.

## Upper bound

The assertion for bounded H follows by using all d≤D. For large H let T=floor(H^(1/4)), and choose Y comparable to a sufficiently small constant times log H so that L=lcm(1,...,Y)^2≤T. Chebyshev's bound log lcm(1,...,Y)=O(Y) permits this choice and gives Y<T. In each dyadic band [P,2P) partition the primes in (Y,T] into successive blocks of product at most T. Start a new block if adding the next prime would exceed T. The product of every two consecutive blocks exceeds T. By pairing disjoint consecutive blocks and using Chebyshev's bound on the sum of the logarithms of the primes, the number of blocks is O(1+P/log T)=O(P/log H) for each nonempty band. Its lower endpoint satisfies P≥Y/2.

Write q=d/gcd(d,L). All residual values q≤D/Y need just the multiples Lq, at a cost O(D/log H). Every remaining q has no prime factor ≤Y, because for each prime s≤Y and e=floor(log_s Y) we have s^(2e)>Y. A surviving factor s in q would force d/q>Y.

There are three cases, according to how many prime factors of q, counted with multiplicity, lie in (Y,T].

1. With zero such factors, use Lq. The upper rough-integer bound gives O(1+D/log T) choices.
2. With exactly one, write q=su, let B be s's block product, and use LBu. The positive integer u≤D/P has no prime factor ≤T. In each band there are O((P/log H)(1+D/(P log T))) choices. Summing over O(log T) bands gives O(D/log H), since the sum of their P is O(T).
3. With two or more, take the two least prime factors s≤t of q and write q=stu. Use v=L u B_s B_t, including a repeated block twice. For s∈[P,2P), t∈[Q,2Q), the remaining u≤D/(PQ) has no prime factor <Q. The rough-integer bound gives O(1+D/(PQ log Q)) choices. Multiply by O(PQ/log² H) for the two prime blocks and sum. The sum of PQ over all bands is O(T²). Writing P=2^a, Q=2^b, the sum of 1/b over pairs a≤b is O(log T). Thus this case also costs O(D/log H).

Each chosen v is divisible by d, since it contains L and a multiple of q. Its size is at most L T² D≤DH. These estimates have absolute constants; the upper bound for rough integers is proved in the accompanying Fourier note.

## Lower bound

First let H≤D^(1/3)/2, and take D sufficiently large. No covering v≤DH can cover two different integers d,e∈(D/2,D] that have no prime factor ≤2H. Indeed the complementary factors a=v/d and b=v/e are <2H. From da=eb and gcd(d,b)=gcd(e,a)=1 one obtains both d|e and e|d.

There are Ω(D/log(2H)) such rough integers in the upper half. Put M=floor(D^(1/3)). For each 2H-rough s≤M, choose any prime P in (D/(2s),D/s]. Then P>sqrt(D) and P>2H when D is sufficiently large. Thus sP is rough, lies in (D/2,D], and determines P and s uniquely. By the prime number theorem in dyadic intervals there are at least c D/(s log D) choices of P, uniformly because D/s≥D^(2/3). Here and below rough means all prime factors exceed the cutoff, and 1 is included.

The harmonic sum of the 2H-rough s≤M is at least c log M/log(2H). In fact each m≤M splits uniquely into a 2H-smooth factor and a 2H-rough factor. Dropping their joint size restriction bounds the harmonic sum of all m≤M above by the product of the rough harmonic sum and the Euler product over primes ≤2H of (1−1/p)^(-1). Mertens' product bound gives O(log(2H)) for this product. This proves the required count and hence the lower bound.

For H>D^(1/3)/2, log(2H) is comparable to log D. There are Ω(D/log D) primes between sqrt D and D, and each v≤DH≤D² contains at most four such primes. Bounded D is absorbed by the absolute constants.

## Status and checks

The proof uses classical Chebyshev, Mertens, and prime number estimates. Its finite arithmetic is independent of Fourier analysis. The Python construction in narrow_cover.py verifies divisibility, the bound DH and the injectivity obstruction for selected D,H. No general theorem was inferred from those finite tests. The exact priority of the covering statement has not been established.

## The same obstruction on the prime frequency grid

The cover lower bound can also apply to actual Fourier arcs, including fractional covers. Suppose 2≤H≤D, 2≤D≤p/m, and p>2D²H is prime. A covering stride v≤DH may use its own smoothing length l_v≥D. For d∈[2,D] take ξ_d to be a nearest integer to p/d. It is nonzero modulo p, and

    ||d ξ_d/p|| ≤ d/(2p) ≤ 1/(2m).

If d does not divide v then the distance from v/d to an integer is at least 1/d. Therefore

    ||v ξ_d/p|| ≥ 1/d − v/(2p) > 3/(4D) > 1/(2l_v).

Consequently a covering arc which hits ξ_d must have stride divisible by d. If the union of the covering arcs contains the original arcs, the covering strides thus form a divisor cover (for d=1 this is automatic). Under the same hypotheses a nonnegative fractional cover must have total weight Ω(D/log(2H)): for H≤D^(1/3)/2 use the pairwise incompatible rough integers in (D/2,D]; their test points are distinct and one v hits at most one. For larger H use the primes exceeding sqrt(D); each v hits at most four. The preceding argument also gives distinct test points, since different reduced reciprocals are separated by at least 1/D²>1/p.

In the campaign application p is of order n, m=floor(n/j⁴), and D and H are logarithmic in n up to fixed powers; its parameters satisfy these grid conditions for large n. This is a limitation for pointwise covers by these single-stride arcs. Estimates that use cancellation or exploit the actual distribution of Fourier mass can go beyond it.

## An exact check at H=2

For every D≥2 one has C(D,2)=D−floor(D/2)−floor(D/3)+floor(D/4). It suffices to cover the integers in (D/2,D], since a suitable power-of-two multiple puts any smaller positive integer there. For v≤2D every cofactor v/d of a covered upper-half integer is one of 1,2,3. A cofactor of 1 cannot share its multiple with another upper-half integer. The only possible pair thus has cofactors 2 and 3, giving the integers 2t and 3t with D/4<t≤D/3, covered by v=6t. These pairs are disjoint: their smaller members are at most 2D/3 and their larger members exceed 3D/4, and each member determines its partner uniquely. Using all pairs saves exactly floor(D/3)−floor(D/4) multiples from the singleton cover. This example checks the endpoint convention and illustrates that the general construction is only optimal up to constants.
