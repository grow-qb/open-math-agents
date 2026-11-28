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
