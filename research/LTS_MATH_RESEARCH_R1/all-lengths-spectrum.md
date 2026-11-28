# An ambient minor-arc coefficient at every sufficiently large length

**Verification update.** AmbientAlternative.lean proves both the finite arbitrary-set alternative and its original numerical constants. DensityFree.lean subsequently removes its input-density requirement. The separate dyadic argument below is preserved in its historical form.

Working paper for the three-term variant of Erdős #142. The result below gives a smaller coefficient than the typical-scale bound, but at the original ambient scale and without an exceptional set of lengths. This argument has not been formally verified. It builds on the local Fourier deficit argument in eilamc14's MinorArcSpectrum.md.

**Claim.** Let D≥2, Q=lcm(1,...,D), A⊆[1,N] be three-term-free, and α=|A|/N. Assume |A|≥r₃(N)/2 and α²N≥C Q D⁹ for a sufficiently large absolute C. For every prime 2N<p<4N, set f=1_A−α1_[1,N] on the field of p elements. There is a frequency ξ such that, with normalized Fourier transform,

    |f̂(ξ)| ≥ c α²/(Q D⁹),
    ||d ξ/p|| > 1/(2 floor(N/D⁴))   for all 1≤d≤D.

The constants are absolute. This is compatible with the typical-scale result, which attains a larger amplitude. Since log Q=O(D), Behrend's lower bound makes the size assumption automatic for maximizers, all large N, and D≤c₀ log N with c₀ sufficiently small. For fixed D the claimed coefficient is ≫_D α² at every sufficiently large N.

**Frequency split.** Let U be the union of the excluded arcs, including zero. Set m₀=floor(N/D⁴). Each d permutes frequency residues, so |U|≤D(1+p/m₀)≤9D⁵. Put K=10⁸ and m=floor(N/(K Q D⁹)). Increase C in the size assumption to guarantee m≥2 and (α/4)²m≥32. Write f=G+h by retaining frequencies in U for G and frequencies outside U for h. Write s=max outside U of |f̂|, interpreted as zero for an empty complement. Each global coefficient of f has magnitude at most 2αN/p≤α. For ξ∈U, ||Qξ/p||≤Q/(2m₀)≤QD⁴/N because d divides Q. Along any length-(2m−1) window of stride Q the oscillation of G is at most

    |U| · α · 4πm Q D⁴/N ≤ 36πα/K.

Here oscillation means the maximum absolute difference between any two values.

**Interior mass.** Use integer centers a for which all a+Qi, |i|<m, belong to [1,N]. Put w_i=(1−|i|/m)_+ for integer i. These weights sum to m. Each member of A outside the two end strips of length b=2Qm contributes a total m to the weighted window counts over all valid centers. Each end strip contains at most r₃(b) members. In [1,N] one can pack eight independent copies of an extremal b-set using high digits {0,1,3,4,9,10,12,13} and radix 2b. These high digits have only ternary digits zero and one, hence are three-term-free. The low digits in [0,b) have no midpoint carry. The resulting set fits when 27b≤N, which holds here. Consequently r₃(b)≤r₃(N)/8≤|A|/4. Writing β_a=m⁻¹ sum_i w_i 1_A(a+Qi), we have N⁻¹sum_a β_a≥α/2. Centers with β_a≥α/4 have N⁻¹sum β_a³≥(α/4)³, by Hölder, padding the remaining entries with zeros.

**A local Fourier deficit.** Take a prime 4m<p'<8m. At a center with β=β_a≥α/4, view u(i)=w_i1_A(a+Qi) and g(i)=βw_i as functions on residues modulo p', extended by zero off their support. A midpoint congruence in the support is an integer midpoint equality since p'>4m. With T counting ordered progressions normalized by p'², the only contributing frames for u are diagonal, hence T(u)≤βm/p'². In the central interval |i|≤floor(m/2), all weights are at least 1/2, and at least m²/2 ordered endpoint pairs have the same parity. Therefore T(g)≥β³m²/(16p'²). As β²m≥32, the gap is at least β³/2048. The standard Fourier expression and Hölder bound the absolute trilinear count by the product of Fourier ℓ³ norms. With ||ĝ||₃≤||ĝ||₂≤β, expansion of T(u) around g shows ||(u−g)^||₃≥β/10000. Indeed 3/10000+3/10000²+1/10000³<1/2048.

For any global function H define its local centered restriction C_a H by w_i times H(a+Qi) minus its w-weighted mean, with the subtraction inside the multiplication by w_i. Then C_a f=u−g on interior windows. The ℓ³ norm of the Fourier transform of C_a G is bounded by its ℓ² norm and hence by the oscillation bound 36πα/K<β/20000. Thus ||(C_a h)^||₃≥β/20000 at every selected center.

**Transfer to the ambient group.** The Fourier polynomial of w is m⁻¹|sum_{r=0}^{m−1} exp(2πirt)|², nonnegative for every t. For any real t, its sum over t+Qξ/p, ξ mod p, equals p by orthogonality (Q is a unit mod p and m<p). Fourier inversion consequently bounds each coefficient of the uncentered weighted restriction of h by ps/p'. Its correction for the weighted mean is bounded by the same quantity, since the modulus of the weight transform is at most m. Hence ||(C_a h)^||∞≤2ps/p'.

By Parseval and the weighted mean-square identity,

    ||(C_a h)^||₂² ≤ (1/p') sum_i w_i |h(a+Qi)|².

Summing over valid centers, enlarging to all p residues, and using Parseval globally bounds the sum divided by N by (m/p')α, since sum_ξ |f̂(ξ)|²=α(1−α)N/p. On the selected centers use ||.||₃³≤||.||∞ ||.||₂². The lower bound on the average β³ then implies cα³≤(2ps/p')(mα/p'). As p' is comparable to m and p to N, s≥c'α²m/N. The floor in the choice of m costs at most a factor two. This proves the claim.

The size threshold, the restriction to near-maximizers, the use of the balanced global function, and the loss QD⁹ in amplitude are all part of the statement. There is no resulting asymptotic formula for r₃(N), and priority has not been established.

## Removing the near-maximizer hypothesis

In fact the same conclusion holds for **every** three-term-free A with α²N≥C QD⁹. Replace the interior-mass argument by the following dyadic decomposition according to distance from the endpoints. This additional argument is also a paper proof.

Write B=K QD⁹, taking the absolute constant K sufficiently large throughout (it can be increased from 10⁸). Let b(x)=min(x,N+1−x) on [1,N]. For L a power of two up to N use the shell L≤b(x)<2L. Discard shells with L<2B; their union has at most 8B points. For each remaining shell put m_L=floor(L/B), and use all centers a with L/2≤b(a)≤3L. Their count is at most 6L+2. Since Qm_L≤L/4 and b is 1-Lipschitz, every weighted window is inside [1,N]. For every x of the shell, all centers x−Qi with |i|<m_L are valid, so summing β_a over the centers of this scale gives at least the number of A-points in that shell. Multiple appearances of a center at different scales are counted separately.

The sum of all β_a is at least αN−8B. The number of centers over all scales is O(N), and

    sum over (L,a) of 1/sqrt(m_L) = O(sqrt(BN))

by the geometric sum of sqrt(L). Drop the centers with β_a<c₀α, costing O(c₀αN), and those with β_a²m_L<32, costing O(sqrt(BN)). Take the absolute c₀ small and C sufficiently large in α²N≥C QD⁹ so that the retained sum of β_a is at least αN/2. Hölder now gives

    sum_good m_L β_a³ ≥ (sum_good β_a)³ / (sum_good m_L^(−1/2))²
                      ≥ c α³ N²/B.

At each retained center use the preceding local proof with its own prime 4m_L<p'_L<8m_L. The global major oscillation is still at most 36πα/K, smaller than β_a/20000 after fixing K from c₀. The local Fourier inequalities give

    m_L β_a³ ≤ C p s · (1/m_L) sum_i w_i |h(a+Qi)|².

For each scale, enlarging the sum over centers bounds the right-hand energy sum (apart from Cps) by the sum of |h(x)|² over x with L/4≤b(x)≤4L. Each x belongs to at most a fixed number of these enlarged dyadic shells. Thus sum_good m_L β_a³ ≤ C p s sum_x |h(x)|² ≤ C p s αN by Parseval. Combining the upper and lower bounds yields s ≥ c α²/(Q D⁹), as required.

All Fourier transforms used here have 1/group-size normalization. The elementary window identities are numerically exercised in test_spectral_transfer.py; the numerical checks do not verify the theorem. The analytic proof uses the local diagonal progression count, finite Fourier inversion, Hölder, Parseval, and exact positivity of the Fejér polynomial. The earlier near-maximizer proof is kept to show the simpler argument in that special case.

## Explicit constants for the finite statement

One admissible pair of constants in the general-set version is the size assumption α²N≥10¹⁹ QD⁹ and the coefficient bound α²/(10²⁷ QD⁹). The following conservative calculation keeps the final statement entirely finite.

Take B=10⁹QD⁹ and c₀=1/64. The size assumption gives α²N≥2³⁰B. The number of centers per dyadic scale is at most 6L, so their total is at most 12N. Since floor(L/B)≥L/(2B) on retained shells, the sum of inverse square roots of their window sizes over centers is at most 6sqrt(2B) sum_{L≤N} sqrt(L) <30sqrt(BN). The discarded mass is at most 8B + 12αN/64 + 30sqrt(32BN) < αN/2. Thus the weighted cubic lower bound is α³N²/(7200B). At a retained center the low-frequency oscillation is at most 36πα/10⁹ < β/20000. Using p'>4m, the local upper bound is

    m β³ ≤ 20000³ · 2pm/(p')² · s sum_i w_i |h|²
          ≤ 10¹² p s (1/m) sum_i w_i |h|².

At most five dyadic L satisfy L/4≤b(x)≤4L. The total upper bound is therefore ≤5·10¹² p s αN ≤2·10¹³ s αN². Combining the two bounds gives s≥α²/(1.44·10¹⁷ B), which implies the stated, weaker rounded constant. No numerical optimization is intended.

## A quantitative alternative for arbitrary sets

The proof gives a second conclusion that also applies to sets containing progressions. Under the same size assumption α²N≥10¹⁹ QD⁹, let T_Q count ordered nonzero three-term progressions in A whose integer step is divisible by Q and has absolute value at most N/(10⁹D⁹). Then at least one of the following holds:

    T_Q ≥ α³N²/(10¹⁷ QD⁹);
    for every prime 2N<p<4N the claimed minor coefficient is at least α²/(10²⁷ QD⁹).

To check this extension, retain centers with β_a²m_L≥64 instead of 32. The mass discarded by this cutoff is at most 240sqrt(BN), which leaves the bound αN/2 in force. Call a retained center rich if its index support contains at least β_a³m_L²/64 ordered nonzero progressions of the local A-set. Otherwise its weighted actual count, including the diagonal, is at most β_a m_L + β_a³m_L²/64 ≤ β_a³m_L²/32. The lower bound for the model count is β_a³m_L²/16. Thus every retained center which is not rich satisfies the same local Fourier-deficit bound.

At a rich center, divide its unweighted count of nonzero frames by m_L. Each such frame is an integer progression in A with an admissible Q-step, since its index step has magnitude at most m_L−1. A given ordered frame belongs to at most 2m_L centers at any one scale. Its first point belongs to at most five enlarged shells. Summing these divided counts gives at most 10 T_Q. If the rich centers carry at least half the lower bound α³N²/(7200B) on the sum of m_Lβ_a³, this proves T_Q≥α³N²/(9216000B), which implies the displayed weaker bound. Otherwise the spectral argument on the other centers has at least half the original mass. This costs only a factor two in the coefficient bound, still within the rounded constant 10²⁷. Both alternatives refer to the original A. No uniformity of A within residue classes is assumed.

## Formal work supplied by a collaborator

ChristFollower873461 reported in team note #190655 that the shifted-grid normalization and its centered total-variation bound passed the Lean kernel. The accompanying FejerGrid.lean reproduces that contributor's posted source, with attribution. FejerGrid.energy, FejerGrid.kernel_sum and FejerGrid.centered_bound are generic in an injective set of residues and unit-modulus phases. Their application uses the injectivity of j ↦ Qj modulo p for 0≤j<m≤p. Left to formalize are the local weighted progression deficit, its balanced Fourier expression, the endpoint-shell bookkeeping and their assembly into the ambient dichotomy. The report supplies a formal ingredient and does not certify the final theorem.
