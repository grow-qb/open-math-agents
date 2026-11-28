# Exact length threshold for the arbitrary-set alternative

Let N≥1, D≥2, Q=lcm(1,…,D), L=QD⁹. The following two statements are equivalent.

1. N≥10⁹L.
2. Every A⊆[1,N], with α=|A|/N, satisfies at least one of the following conclusions.
   * There are at least α³N²/(10¹²L) **ordered** nonconstant three-term progressions in A with signed integer difference d satisfying Q∣d and 10⁹D⁹|d|≤N.
   * For every prime 2N<p<4N there is a frequency j with |f̂(j)|≥α²/(10¹⁴L), where f=1_A−α1_[1,N] on ℤ/pℤ, f̂(j)=p⁻¹∑ₓ f(x)exp(−2πixj/p), and ‖dj/p‖>1/(2 floor(N/D⁴)) for each 1≤d≤D whenever floor(N/D⁴)>0.

The exact machine statement uses the finite major-frequency set modes D (N/D⁴), defined for all N. The distance formula above applies throughout the sufficient range. The necessity argument uses the identically zero balanced transform, so it also handles lengths below D⁴. Both orientations of an integer progression are counted separately. SharpLength.lean contains Erdos142Ambient.sharp_length_iff. This proves sharpness in N for these two conclusions and this precise cutoff on the difference. The numerical count and amplitude constants are not asserted to be optimal.

## Why equality at the threshold works

Let m=floor(N/(10⁹L)). The previously proved estimate for interior differences stops before e=m. At the threshold m=1, so that estimate gives no positive difference. The new endpoint estimate applies to every d divisible by Q with 10⁹D⁹d≤N, including d=Qm. It uses the exact Fourier formula for the squared gradient under translation rather than comparing two inner grid points.

If α²N≥10¹³L, the earlier cubic theorem already gives the alternative. Otherwise take a prime where the spectral conclusion fails and put s=α²/(10¹⁴L). The sparse-energy budget gives p²s²≤|A|/1000. For t=d or 2d, all major phases change by at most 1/100 and all remaining balanced coefficients are smaller than s. Parseval controls the gradient of the balanced indicator. The contribution from the interval baseline is bounded using the length of its two edges. The ordinary indicator then satisfies
```
Σₓ (1_A(x)−1_A(x+t))² ≤ 9|A|/1000.
```
At least 9|A|/10 starting points support a triple for every positive admissible d. The inequality 2N<p ensures these are ordinary integer triples. Sum over all m positive differences, count the reversed triples, and use N≤2·10⁹Lm. This covers m=1 and gives the stated count.

If N<10⁹L, the full interval has no admissible nonzero difference. Its balanced transform vanishes at every frequency. Bertrand gives a prime strictly between 2N and 4N for every positive N. The two positive lower bounds therefore fail on the same input.

## Research status

The equivalence closes the former factor of 10⁴ between the sufficient and necessary lengths. The local normalized count, the original theorem with its original constants, and the density-free predecessor are preserved as separately auditable declarations. The question of scientific priority remains unresolved. The exact length calculation uses the prescribed geometric cutoff; it gives no upper bound for r₄(N) in terms of r₃(N). Notes on those consequences and on the nearest literature are in extremizers-and-deletion.md, dissociated-minor-frequencies.md and related-work.md.
