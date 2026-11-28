# A transverse two-interval construction for the three-term function

Write (t,v) for coordinates in the unit torus. In the lower layer 0≤t<1/2, allow an interval centered at v=0 of width min(1/2,1/6+t). In the upper layer 1/2≤t<3/4, allow two equal intervals centered at v=±1/4 whose combined width is min(1/2,5/3−2t). For 3/4≤t<19/24 use the same two centers with combined width 19/12−2t. The last strip contributes an additional area 1/576 over the first two strips' 7/24. The ideal open region has area 169/576. The finite construction below discards boundary cells and a strip just below t=1/2.

## Geometric certificate

Normalize the modulus to P, write t for its nonnegative first-coordinate lift, and put z=4v−kP. Here k is a multiple of four in the lower layer and is odd in the upper layer. Choose the integer mesh with 1536 horizontal strips and 6144 transverse units. The source files verify the following on a scaled rectangle inside each strip.

* If three residues form a modular progression, the carry (t₀−2t₁+t₂)/P is zero or one. For a hypothetical negative carry, both endpoints cannot be upper. If both are lower, the transverse second difference would be 2 modulo 4 in units of P, but its magnitude is strictly less than 2P. With one upper endpoint the coefficient of P must be odd. The upper transverse width above t=3P/4 forces its magnitude strictly below P.
* With zero first carry, at three lower points the transverse second difference is divisible by 4P and has magnitude below 4P. At three upper points divisibility by 2P suffices. With mixed endpoints their first-coordinate difference is at least P/3072.
* With the integer energy E(t,z)=943718400t²+z² these cases give (t₀−t₂)²+(z₀−z₂)² ≤ 4(E₀+E₂−2E₁).
* At P=6144R, R≥1, the alphabet injects into (ℤ/Pℤ)² and has exactly 4R²·2760198 elements. Its density A=460033/1572864 exceeds 7/24 by 427/524288. The finite mesh count is reduced inside the Lean kernel.

The two-dimensional torus and energy method are due to Elsholtz, Hunter, Proske and Sauermann. Their Proposition 2.2 gives area approaching 7/24. The transverse coordinate above uses one interval in the lower layer and two intervals in the upper layer, and the last triangular strip survives mixed-layer carries. The formal status at this checkpoint consists of the four modules through ThreeLayerAlphabet, each compiled and independently replayed. The integer-interval corollary is under verification. Independent scope and priority checks are invited. [EHPS](https://arxiv.org/abs/2406.12290)
