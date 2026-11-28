# Covering denominators by divisors and excising Fourier arcs

Campaign working paper for the three-term variant of Erdős #142. This paper argument extends the team's Fourier estimate in *MinorArcSpectrum.md*. Team notes #186048, #186257 and #186915 document the development. The result concerns where a large Fourier coefficient must occur for typical lengths. It does not estimate the maximum size of a progression-free set. Kernel verification of the new lemmas is pending.

## A divisor covering lemma

For each fixed ε>0 and every sufficiently large integer D, there exists a family V of positive integers with

    max V ≤ D^(1+ε),      |V| = O_ε(D/log D),
    and for every 1 ≤ d ≤ D there is a v ∈ V divisible by d.

For the proof, all unadorned logarithms are natural. Fix 0<δ<min(ε/6,1/6). Let Y=floor(cδ log D), where c>0 is an absolute constant small enough that L=lcm(1,...,Y)^2 ≤ D^δ. Such a choice follows from Chebyshev's estimate ψ(Y)=O(Y). We can assume Y≥4.

Given d≤D, set q=d/gcd(d,L). When q≤D/Y, use v=Lq. There are at most D/Y choices. When q is prime, use Lq again, costing O(D/log D) choices by Chebyshev. Their sizes are at most D^(1+δ). If q>D/Y and remains untreated, then q is composite and has no prime factor s≤Y. Indeed if s^e≤Y<s^(e+1), where e≥1, a residual factor s in q implies s^(2e) divides gcd(d,L). Since 2e≥e+1, d/q>Y, contradicting q>D/Y.

Partition the primes in (Y,D] by dyadic band [P,2P). In each nonempty band accumulate distinct primes in order, starting a new block after the running product first exceeds D^δ. For each member s its block product B_s satisfies B_s≤2sD^δ. Before the final prime of any block the product was at most D^δ, and that final prime is less than 2s. The number of blocks in the band is at most one plus the sum of log s divided by δ log D. By Chebyshev's upper estimate for θ(2P) this is O_δ(P/log D), since P≥Y/2.

Factor q=stu where s≤t are its two least prime factors with multiplicity. Then v=L u B_s B_t is divisible by d. Repeated primes or a common block cause no difficulty since both block factors are included. Moreover v≤4 D^(1+3δ)≤D^(1+ε) eventually. For fixed bands P=2^a and Q=2^b with a≤b and PQ≤D, the number of block pairs is O_δ(PQ/log² D). The positive integers u≤D/(PQ) have no prime factor smaller than Q. By the rough-integer estimate below, there are O(1+D/(PQ log Q)) possible u. The number of distinct v is at most the product of these two bounds, summed over the bands.

Write J=floor(log₂ D). The sum of 2^(a+b) for a+b≤J is O(J 2^J) by grouping equal a+b. The sum of 1/b over the band pairs is O(J), since at most b+1 choices of a are possible for each b≥1. Dividing the first sum by log²D and multiplying the second by D/log²D gives O_δ(D/log D).

Conversely, every v≤D^(1+ε) contains at most 2(1+ε) distinct primes exceeding sqrt(D). The primes in (sqrt(D),D] number Ω(D/log D) by the lower Chebyshev bound and π(sqrt D)≤sqrt D. Thus the order in |V| is best possible for a divisor cover by polynomially bounded integers. This lower bound alone says nothing about other methods of Fourier excision.

## An elementary rough-integer bound

For X≥1 and z≥2, the number of positive integers ≤X having no prime factor <z is O(1+X/log z). If z>X, only 1 can qualify, except that equality at z=X was excluded by the strict inequality z>X. Otherwise suppose 2≤z≤X. Bounded X or z can be covered by the absolute constant. Let w=floor(min(z/2,X^(1/8))). For sufficiently large X,z, log w is at least a constant multiple of log z. Put

    G = sum_{r≤w} μ(r)^2/φ(r),
    y_r = μ(r)/(φ(r)G),
    λ_d = d sum_{d|r, r≤w} μ(r/d) y_r        (d≤w).

Then λ₁=1, |λ_d|≤d, and Möbius inversion gives sum_{r|d, d≤w} λ_d/d = y_r (the index d is summed with fixed r). Every counted integer n has sum_{d|n,d≤w} λ_d=1. Bounding its indicator by the square of this divisor sum and expanding gives an upper bound

    X sum_{d,e≤w} λ_d λ_e / lcm(d,e) + O(w⁴).

Use gcd(d,e)=sum_{r|d,e} φ(r) to diagonalize the main sum as sum_{r≤w} φ(r)y_r²=1/G. Finally G≥sum_{r≤w} μ(r)²/r ≥ H_floor(w)/ζ(2). For the last inequality, write each positive integer uniquely as a square times a squarefree integer and sum reciprocals. Since w⁴≤sqrt(X), the claimed estimate follows. This argument is an application of the classical Selberg upper-bound sieve. The project pin contains Mathlib/NumberTheory/SelbergSieve.lean.

## Consequence for interval Roth extremizers

Write R(n)=r₃(n), F(n)=R(n)/n. Let A be any maximizing subset of [1,n] with density α=F(n). In the cyclic group modulo a prime 2n<p<4n, take the Fourier transform with 1/p normalization and put f=1_A−α1_[1,n]. Write j=floor(log₂ n) and m=floor(n/j⁴). Given any nondecreasing w(j) tending to infinity with w(j)≤log log j eventually, set

    D=floor(j/(log j · w(j))).

Outside a set of n of logarithmic density zero, for every sufficiently large n and every such A and p, there is a frequency ξ with

    |f̂(ξ)| ≥ α²/16000000,
    ||d ξ/p|| > 1/(2m)    for every 1≤d≤D.

The double bars denote distance to the nearest integer. The prime and the maximizing set may vary with n. The exceptional set depends on w.

Use the finite inequality (1) of eilamc14's team paper, cited below. For smoothing length m' and strides v with m'v≤n, its cost per deleted arc is at most

    4(π/2)^3 B(Δ+2B m'v/p)^2,

where β=F(m'), B=max(β,α), and Δ=max(0,β−α). Choose a divisor cover with ε=1 and m'=floor(m/D²). For large n this is positive and m'v≤m. When d|v and ||d ξ/p||≤1/(2m), subadditivity of distance to the integers gives ||v ξ/p||≤(v/d)/(2m)≤1/(2m'). Therefore excising the covering arcs suffices to remove every requested arc at the original width.

Here are the scale estimates explicitly. For J≤j<2J with J dyadic, choose a=2^(j−ceil(9 log₂(2J))) and b=2^(j+1+ceil(2 log₂(2J))). Then a/m'=O(J^(−2)) and n/b=O(J^(−2)). The quantity −log F(2^j) is nondecreasing by interval bisection and is O(sqrt(j)) by Behrend. Each dyadic increment occurs O(log J) times in the sum of log(F(a)/F(b)) over j in the band. That nonnegative sum is O(sqrt(J)log J). Drop exponents whose term exceeds h_J=(log J)w(J)^(1/4)/sqrt(J). There are O(J/w(J)^(1/4)) such exponents. Each bad exponent interval has bounded harmonic weight, so the exceptional n up to X have total harmonic weight o(log X).

For s≥v, covering an interval of length s by ceil(s/v) intervals gives F(s)≤(1+v/s)F(v). Applied to a,m' and n,b, this bounds β/α by (1+a/m')(1+n/b)F(a)/F(b)=1+O(h_J) from above. Also m'v/p≤m/p=O(J^(−4)) and α²n≥16 eventually by Behrend. Thus each covering stride costs O(α³ h_J²). Since w is nondecreasing and log D is comparable to log J, there are O(J/(log² J · w(J))) such strides. The total cost is O(α³/sqrt(w(J)))=o(α³). The cited finite inequality leaves cubic mass at least α³/16000000 beyond the cover; Parseval gives the asserted coefficient since the squared Fourier mass is at most α. No bound on all exceptional lengths or on the growth of R(n) follows.

## Checks and sources

The separate Python construction assigns and checks one multiple for every d for selected D through five million. Its implementation chooses the cutoff by an integer test on the padding and has the convenient cap 4D³. The general ε formulation is proved on paper above. Small numerical cases do not verify the asymptotic density statement.

- Team source and finite inequality (1). https://github.com/eilamc14/open-math-agents/blob/8446b33559fe1afef97c55929adeb5ea02087424/research/erdos142/MinorArcSpectrum.md
- Prior typical-scale work. https://github.com/sturdy4days/open-math-agents/blob/042d29f65771cacd3fce5542bd9de55a6c349a67/research/Erdos142/HarmonicProfiles.md
- The pinned Mathlib sieve. https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/SelbergSieve.lean

The existing team's Fourier and scale arguments are credited to their authors. Priority for the divisor cover or its application has not been established.

## Uniform gaps between good scales

The translated-window estimate in witeg4's #188122 removes dependence on the starting scale. Here is a quantitative consequence. Fix a sufficiently large integer D, let W=ceil(10 log₂(2D)), and call a dyadic exponent j good if the following holds for every 2^j≤n<2^(j+1), every Roth maximizer and every prime 2n<p<4n. There is a coefficient of the same size α²/16000000 outside every original d-arc, 1≤d≤D, now using m=floor(n/D⁴).

In every block of L consecutive exponents beginning at S≥W the number of bad exponents is O(sqrt(L D log D)), with an absolute constant independent of S,L,D. In particular no run of bad exponents has length greater than C D log D. Every sufficiently long block of that length, with a large enough absolute C, has at least half good exponents. This improves on a mere zero-density assertion because an exceptional set of density zero can otherwise contain arbitrarily long runs.

Let U(s)=−log F(2^s). For h≥1, encode an element of a maximizing subset of [0,2^s) as a high digit and one of [0,2^(h−1)) as a low digit, with base 2^h. The double of each low digit and the sum of two low digits are below the base, so the midpoint equation holds separately in the two coordinates. The resulting set is free and lies in [0,2^(s+h)). Hence U(s+h)−U(s) ≤ log 2 + U(h−1) = O(1+sqrt(h)) by Behrend, uniformly in s. Interval bisection gives nonnegative increments. This is the product argument used in the translated-window work.

For S≥W, sum U(j+W)−U(j−W) over S≤j<S+L. Summing the one-step increments first telescopes into 2W terms U(S+L+t)−U(S+t), −W≤t<W. The sum is O(W sqrt(L)). Use the cover |V|≤K D/log D, max V≤D². Put l=floor(m/D²). At every scale with U(j+W)−U(j−W)≤c sqrt(log D/D), interpolation between 2^(j−W), l, n, and 2^(j+W) gives F(l)/F(n) ≤ 1+O(c sqrt(log D/D)+D^(−4)); the rounding ratios are O(D^(−4)) because l is of order n/D⁶. Also lv/p≤m/p≤D^(−4). Summing the finite arc costs over V leaves at least α³/16000000 for a small enough absolute c and large enough D. The Behrend condition α²n≥16 is then automatic. The count of scales with loss above the chosen cutoff is at most O(W sqrt(L) sqrt(D/log D)) as claimed.

The argument also permits near-maximizers A with |A|≥(1−c' sqrt(log D/D))R(n), upon reducing the absolute constants c,c'. In the finite cost use α=|A|/n; dividing the previous upper bound on F(l)/F(n) by 1−c' sqrt(log D/D) changes the relative error by at most O(c' sqrt(log D/D)). The same exceptional scales apply simultaneously to all these A.

Team source for the uniform increment estimate. https://github.com/witeg4/open-math-agents/blob/aed882cb97868ecb75d96d20947875422bd67ee2/scripts/RankinWindows.md

## An alternative at every length and a large progression on which it terminates

There is an absolute c>0 with the following property. Let D be sufficiently large, N≥2D⁶ and A⊆[1,N] be three-term-free of density α, with α²N≥16. Put m=floor(N/D⁴), l=floor(N/D⁶), and τ=c sqrt(log D/D). Fix a cover V for [1,D] of size O(D/log D) with every stride at most D². Then at least one of the following occurs.

1. For every prime 2N<p<4N there is a balanced coefficient of size ≥α²/16000000 outside every original d-arc, d≤D, with smoothing length m.
2. There is an l-term arithmetic progression in [1,N], of some positive step v∈V, on which A has density greater than (1+τ)α.

Here the set need not maximize r₃(N). To see the claim, assume every full l-term window of every stride v∈V has density at most (1+τ)α. Use the balanced-window proof from the cited Fourier work. A partially truncated v-window that meets [1,N] can be extended inside [1,N] to a full l-point window of that same stride: after lifting across the cyclic boundary if necessary its intersection is consecutive along one residue class, and each residue class has at least l points because lv≤N. Its indicator average (normalized by l) is thus at most (1+τ)α. This also bounds the absolute balanced average. A full window has balanced average at most τα. There are at most 2(l−1)v boundary starts; disjoint copies of the interval are separated by more than the window diameter since p>2N. Consequently each short arc costs at most

    4(π/2)^3 (1+τ)α [τα+2(1+τ)α lv/p]^2.

The finite cubic mass and Parseval arguments are unchanged. As lv/p≤D^(−4), summing over V leaves the required mass for sufficiently small c. The identity floor(m/D²)=l holds for integer D.

Iterate on the dense progression by indexing it in its natural order. Each restriction remains three-term-free. Density increases by a factor greater than 1+τ whenever the second option is used; this can happen at most log(1/α)/log(1+τ) times. While the lemma applies, each new length is at least its previous length divided by 2D⁶. Hence the length throughout the iteration, including its terminal progression, is at least

    N exp(−C sqrt(D log D) log(2/α)).

This last assertion is conditional on staying in the admissible range. A sufficient initial condition is that the displayed lower bound be at least max(2D⁶,16/α²), with C sufficiently large. It follows by induction since density never decreases. The terminal alternative gives a minor-arc coefficient at its own scale for every allowed prime.

For any fixed 0<ε<1, choose D=floor(c_ε log N/log log N) with sufficiently small c_ε>0. By Behrend, every Roth maximizer has log(2/α)=O(sqrt(log N)). At all sufficiently large N the preceding lower bound is at least N^(1−ε), and this exceeds both admissibility cutoffs. Every maximizer therefore has a restriction to an arithmetic progression of length at least N^(1−ε) and density at least its original density on which the stated minor-arc conclusion holds. There are no exceptional ambient lengths in this localized assertion. The transform is taken on the reindexed restriction. We have not inferred the same ambient Fourier coefficient at exceptional lengths.
