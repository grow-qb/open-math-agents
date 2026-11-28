# Independent minor frequencies in progressions of arbitrary forbidden length

Let A be a nonempty subset of [1,N] without an arithmetic progression of length K+1 and positive integer difference, with K≥1. Work at any prime p>2N. Write f=1_A−(|A|/N)1_[1,N] and normalize the Fourier transform by 1/p. Fix D≥2 and Q=lcm(1,…,D). A frequency j is minor if ‖dj/p‖>1/(2 floor(N/D⁴)) for every 1≤d≤D. Define T to consist of the minor frequencies with |f̂(j)|²≥|A|/(32Kp²).

**Number of frequencies.** For every integer r≥0 satisfying 100K·QD⁴·(64K)^r≤N, T has more than r elements.

**Additive independence.** For every integer r≥1 satisfying
```
100K · QD⁴ · (64Kr)^r ≤ N,
```
T contains a family H of more than r frequencies with all its subset sums distinct modulo p. This is Mathlib's AddDissociated predicate. In particular, repetitions, opposite frequencies, or one nonzero frequency and its short signed combinations cannot explain the entire conclusion. Each coefficient in H is at least √(|A|/(32K))/p in modulus. This scale can be much smaller than the density-squared coefficient of the counting dichotomy.

**Simultaneous exclusion.** Fix any generator set G and any radius R≥1. One may discard all major frequencies and all sums of at most R elements of ±G, with repetition. At least |A|/(16Kp) squared mass remains if 100K·QD⁴·(64KR)^|G|≤N. Apply simultaneous approximation to the dilated generators QG. It produces a common multiple q of Q whose phase varies by at most 1/(4KR) on G. Multiplication of phases and telescoping bound the variation on every word of length R by 1/(4K). Divisibility by Q keeps all major phases slow at the same q. The run-endpoint and Parseval argument in spectral-tails.md applies to the union. Frequencies below the stated threshold can collectively account for at most |A|/(32Kp). Thus T escapes the bounded span. The standard maximal-dissociated-subset lemma from Mathlib gives H.

**Exact extremizers.** The pinned maxCard(K+1,N) is attained by a nonempty set for every N≥1. Such a maximizing set satisfies the result at every prime p>2N, with the same maximizing set chosen before p. The formal logarithmic budget permits D≤log(N)/100, log(N)≥256, whenever log(100K)+r log(64Kr)≤log(N)/2. For each fixed K this permits r of order log(N)/log log(N) as N grows. The declared finite condition in OfficialMinor.lean contains all constants. A lower bound on the number of independent frequencies does not by itself compare the sizes of maximizers for different progression lengths.

## Where an energy bound is automatic

For arbitrary A inside an interval I, let α=|A|/|I| and V=(1−α)|A|. Parseval gives total balanced energy V/p. The triangle inequality bounds each coefficient by 2V/p. Consequently every frequency set U with 8|U|V≤p misses at least half the energy, even if A contains progressions of every relevant length. SparseBaseline.lean verifies this baseline. It also applies to densely occupied intervals when the complement is sufficiently small. The rank and progression hypotheses of the result above should be assessed against this automatic regime.

Chang's structural theorem concerns upper bounds on the dimension needed to cover Fourier coefficients of the ordinary indicator above a threshold relative to |A|. Green's Theorem 1 records this statement and his constructions examine sharpness. Our lower bound concerns coefficients of a balanced interval indicator, after discarding prescribed rational arcs, at a threshold of order √|A| in the unnormalized transform for fixed K. No inference about priority follows from the different thresholds. The use of dissociated sets, signed spans and the maximality argument is classical. [Green, Some constructions in the inverse spectral theory of cyclic groups](https://people.maths.ox.ac.uk/greenbj/papers/constructions-inverse-spectral.pdf) · [Pinned Mathlib implementation](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/Additive/Dissociation.lean)

## A finite diagnostic of the amplitude

The companion check_spectral_examples.py generates seven projective-plane difference sets of orders 7 through 193. For each set it checks with integers that every nonzero cyclic difference occurs exactly once. This excludes ordinary three-term progressions in the integer representatives. The sets are shifted into [1,N], where N=q²+q+1, and tested at the first prime above 2N. For D=2 the computed maximum minor modulus, divided by √|A|/p, ranges from 1.797 to 2.249. The table stores floating-point FFT results alongside exact cardinalities. This finite experiment supplies no uniform upper bound. Extending the exact cyclic difference identity to the incomplete, interval-balanced transform at every ambient prime is a separate analytical question. [Singer, A theorem in finite projective geometry and some applications to number theory (1938)](https://doi.org/10.1090/S0002-9947-1938-1501951-4)
