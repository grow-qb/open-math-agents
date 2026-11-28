# Progression-free sets retain Fourier energy outside prescribed frequencies

Let A⊆[1,N], α=|A|/N, and let p>2N be prime. Embed the interval in ℤ/pℤ, put f=1_A−α1_[1,N], and use the normalization f̂(j)=p⁻¹∑ₓ f(x)exp(−2πixj/p). All estimates below refer to the balanced indicator of this original interval. The input may have any density.

* If A contains no four-term arithmetic progression of positive integer difference, then for each 1≤q≤N/100,
  the sum of |f̂(j)|² over ‖qj/p‖>1/64 is at least |A|/(32p). Here ‖·‖ denotes distance to the nearest integer.
* For the same A the sum outside the major arcs ‖dj/p‖≤1/(2 floor(N/D⁴)), 1≤d≤D, is at least |A|/(32p) if D≥2 and N≥100 lcm(1,…,D)D⁴. This estimate concerns squared mass and allows a smaller length than the cubic counting dichotomy.
* Still for four-free A, every frequency set F with 100·64^|F|≤N leaves at least |A|/(32p) outside F. This includes selecting the largest coefficients after observing A.
* More generally take an integer K≥1 and suppose A contains no nonconstant (K+1)-term progression. If 100K(64K)^|F|≤N then ∑_{j∉F}|f̂(j)|²≥|A|/(16Kp). The pinned Formal Conjectures predicate appears without modification in Erdos142Ambient.official_spectral_tail.

The total balanced squared mass is |A|(1−α)/p by Parseval. In particular these lower bounds retain a definite fraction of the total whenever the set is nonempty. They apply to exact extremizers of any fixed progression length. The estimates give information about those extremizers' Fourier coefficients while leaving their unknown cardinalities on the right-hand side.

## Proof

Choose a positive shift q. If every run of occupied points in direction q has at most K terms, each occupied point precedes a transition from occupied to unoccupied by at most K−1 shifts. Summing the resulting covering inequality gives 2|A|≤K∑ₓ(1_A(x+q)−1_A(x))². For 100Kq≤N and p>2N, modular progressions started in A lift to ordinary progressions throughout the first K shifts. Removing the interval baseline costs at most 4α²q in its squared gradient.

Parseval expresses the squared gradient of f as p∑ⱼ|exp(2πiqj/p)−1|²|f̂(j)|². On frequencies with phase change at most 1/(4K), the total contribution is bounded by |A|/(16K²); on the complement the squared phase change is at most 4. Combining the inequalities gives the stated tail. At length four, keeping the constants for K=3 in a separate argument gives the stronger cutoff and mass above.

For a prescribed F, place the phase vectors indexed by integers 0,…,B^|F| into B^|F| equal boxes, using B=64K. Two vectors share a box. Their positive index difference q≤B^|F| has ‖qj/p‖≤1/B for every j∈F. The length assumption ensures the shift fits into the interval. For the rational arcs use q=lcm(1,…,D) and the explicit common-stride phase bound. The Lean proofs include all modular representatives and endpoint inequalities.

## Literature and collaboration

Croot's 2007 article studies the tail after the largest Fourier coefficients of a nonnegative function on the additive group of a finite field of fixed characteristic. Its Theorem 1 gives weighted three-term counts under spectral-tail and mean hypotheses. Croot also proved a result about the individual ordered coefficients of three-free supports. This is direct prior work on the relationship between a diffuse spectrum and the absence of three-term progressions. Our hypotheses concern ordinary progressions of arbitrary length in an interval embedded in a cyclic group, and our transform subtracts the interval baseline. Our argument uses the elementary endpoint bound and simultaneous Dirichlet approximation. These comparisons do not establish priority for the finite inequalities. [Croot, On the Decay of the Fourier Transform and Three Term Arithmetic Progressions](https://combinatorialpress.com/article/ojac/vol2/Croot_2007.pdf) · [Croot, Subsets of Fₚⁿ without three term arithmetic progressions have several large Fourier coefficients](https://ecroot.math.gatech.edu/many.pdf)

Desk notes #200313 and #200439 concern extraction by scales and the limits of a single translate on near-extremizers. The present energy inequalities hold for every admissible shift or every admissible list of frequencies. They give no three-free extraction of the size required by the assigned r₄/r₃ comparison.
