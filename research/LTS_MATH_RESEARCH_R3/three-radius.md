# The exact leading radius for three-free midpoint bases

For the local midpoint radius defined in RadiusComparison, rho₃(N)/N tends to 1/3. The finite lower bound 3 rho₃(N) ≥ N+2 is exact on infinitely many N. In conjunction with the square law for all k≥4, this resolves both regimes of this auxiliary extremal problem.

If B is feasible, every x in [B,N−B] is absent from the three-free witness. At x=B the upper endpoint B+d of its representing pair is below 2B and must lie outside that interior interval. This gives N≤3B−2. The case N<2B obeys the same bound.

For Q=3ᵏ7ᵐ and M=(Q−1)/2 take two three-free sets U,V in [0,M]. Their m low base-seven digits are respectively in {0,2,3} and {0,1,3}. Their k upper ternary digits are in {0,1}. Each low additive digit from 0 through 6 is available, and each upper digit from 0 through 2 is available with the digit of U at least the digit of V. Thus U+V=[0,2M], with a representation v−u≤(7ᵐ−1)/2 for every target. No carries in a three-term relation can pass the half-width digit bound.

The separated sets 1+U and 2M+3+V form one three-free subset of [1,3M+4]. They supply short symmetric neighbors at every required interior center. At pure ternary scales the optimal radius is exactly M+2. To fill all scales, a finite geometric mesh of numbers 3ᵏ7ᵐ hits every sufficiently large multiplicative interval [n,(1+ε)n] with m bounded in terms of ε. SmoothScales gives a self-contained integer pigeonhole proof. The bounded skew disappears in the limit.

All four new modules were checked with Lean 4.33.1, leanchecker and the transitive axiom allowlist. Complete 3-AP-free sets and arithmetic-mean saturation in finite groups are treated by Bence Csajbók and Zoltán Lóránt Nagy in [arXiv:2401.06283](https://arxiv.org/abs/2401.06283). Their targets, ambient groups and boundary conditions differ. No priority claim is made. This result determines an auxiliary local radius and leaves the asymptotic growth of r₃ open.
