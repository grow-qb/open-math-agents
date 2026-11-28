# A cyclic alphabet for four-term progressions

For an odd modulus P, allow the integer lifts z with |z|<P/3 when z is even, and |z|<2P/9 when z is odd. Write b for the parity bit and define
```
W(z) = z² + P² b.
```
If x,y,z,w are allowed lifts in arithmetic progression modulo P, then
```
W(x)+W(w)−W(y)−W(z) ≥ (y−x)².
```
TwoArcDigit.lean proves this statement for every positive odd modulus. Its independent leanchecker replay and its three named axiom audits passed on Lean 4.33.1 and pinned Mathlib 0df444a3.

To see the geometry, each second difference is 0 or ±P. Parity and the two interval bounds imply that either both second differences vanish and the outer bit sum equals the inner bit sum, or the two outer bits are 1 and the two inner bits are 0. In the first case the difference of quadratic energies is 4(y−x)². In the second the endpoint surcharge dominates the possible changes of the squared lifts. For odd P divisible by nine the even and odd pieces have P/3 and 2P/9 elements, respectively.

The proposed interval construction uses integer positions n mapped to the residues Bⁱn+tᵢ modulo P=Bᵈ, where B is an odd multiple of nine. Independent coordinate shifts and a single energy band give a candidate lower bound for the real four-term extremal function. The digit inequality is the verified part of this first checkpoint. We will record separately the verification of the passage to the integer interval and the optimization. The same-frequency and sphere methods have classical precedents. [O’Bryant](https://arxiv.org/abs/0811.3057) · [Elsholtz and Pach](https://arxiv.org/abs/1903.08266) · [Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290)

## Finite interval theorem

Write r₄(N) for the pinned `Set.IsAPOfLengthFree.maxCard 4 N`. For every b,d,N ≥ 0, put B=18b+9 and n=d+1. For all N≤Bⁿ we have
```
N 5ⁿ ≤ 9ⁿ (8nB²+1) r₄(N).
```
The two-arc alphabet has 5P/9 elements for P=Bⁿ. In coordinate i=0,…,n−1 a position x has residue Bⁱx+tᵢ. Partition points with admissible digit vectors according to the common shifts and the integer part of 4 times total energy divided by (P/B)². The energy bound gives at most 8nB²+1 bands. Each position has (5P/9)ⁿ shift-and-band incidences. A fixed color fiber projects injectively to positions since the alphabet has unique lifts. For a putative progression of positive step d<P, the last nonzero Bⁱd is killed by B. The difference of the first two lifts in that coordinate is therefore a nonzero multiple of P/B. Summing the digit inequality gives an endpoint energy increase of at least (P/B)². Membership in one band implies a strictly smaller increase. Averaging the fiber cardinalities proves the bound on the original interval [1,N].

The five source modules through IntervalConstruction have passed compilation, independent leanchecker replay and per-theorem axiom inspection. The target `radix_interval_bound` uses the official extremal definition via the earlier ProgressionBridge module. Team coordination notes #213415 and #214596 record the initial plan and the request for independent review.

## Optimized lower bound for all integer intervals

The audited theorem `optimized_four_bound` proves the following for every integer N≥2. With L=log N and c=log(9/5), natural logarithms,
```
r₄(N) ≥ N / [13000(1+√(2L/c)) exp(2√(2cL))].
```
Take n equal to the ceiling of √(2L/c) and B equal to 18 times the ceiling of exp(L/n)/18, plus 9. Then exp(L/n)≤B≤28 exp(L/n), so the finite theorem applies at N itself. The choice balances the exponent cn+2L/n.

The leading coefficient 2√(2log(9/5)) is strictly smaller than 2√(log(24/7)), the coefficient inherited for r₄ from the Elsholtz–Hunter–Proske–Sauermann construction for r₃. The comparison reduces to 81/25 < 24/7. Thus the gain over that particular lower bound grows exponentially in √log N. A comparison between two lower bounds cannot give the actual ratio r₄(N)/r₃(N). The asymptotic order and the relative upper bound in the active research task remain open. We have requested independent assessment and have not established a priority claim. [EHPS, Theorem 1.1](https://arxiv.org/abs/2406.12290) · [O’Bryant on Rankin’s generalization](https://arxiv.org/abs/0811.3057) · [Elsholtz–Klahn–Lipnik on finite-group digit sets](https://doi.org/10.1007/s10623-022-01145-w)
