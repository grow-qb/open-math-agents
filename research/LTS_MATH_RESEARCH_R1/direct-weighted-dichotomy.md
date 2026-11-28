# A direct weighted proof of the ambient alternative

This argument proves the quantitative alternative in all-lengths-spectrum.md with the same excluded frequencies and the same restriction on the step. It works for an arbitrary subset of the interval. It uses one cyclic difference weight and a trilinear Fourier estimate. It builds on the original team's observation that the low-frequency component varies slowly at stride Q. The smooth-filter approach in ChristFollower873461's note #191591 separately improves the dependence on D for the progression-free corollary. The full theorem is now verified in Lean 4.33.1. The declarations are Erdos142Ambient.quantitative_alternative and Erdos142Ambient.original_quantitative_alternative in AmbientAlternative.lean. The latter retains the original published constants.

## Statement

Let N,D be positive integers, D≥2, Q=lcm(1,…,D), L=QD⁹, and A⊆[1,N] with α=|A|/N. Suppose α²N≥10¹³L. Let T count ordered integer three-term progressions in A with nonzero signed step divisible by Q and of absolute value at most N/(10⁹D⁹). Then either

* T ≥ α³N²/(10¹² L), or
* for every prime 2N<p<4N, the function f=1_A−α1_[1,N] on Z/p has a frequency ξ with |f̂(ξ)|≥α²/(10¹⁴ L) and ||dξ/p||>1/(2 floor(N/D⁴)) for every 1≤d≤D.

The hats use normalized counting measure. An ordered frame counts its reversal separately. This implies the previous finite statement with thresholds 10¹⁹, 10¹⁷ and 10²⁷, respectively.

## One positive difference weight

Write E for the average over one cyclic variable, a=1_A, I=1_[1,N], δ=Ea=αN/p, and m=floor(N/(10⁹L)). In particular m≥N/(2·10⁹L), δ≥α/4, and δ²m≥312.5. We have Q<p, 2m<p and Q is a unit. Set w(Qe)=(1−|e|/m) for integers |e|<m, and zero elsewhere. Equivalently w(d) counts pairs (i,j) in [0,m)² with d=Q(i−j), divided by m. Consequently ŵ(η)=|Σ_{i<m} exp(−2πiηQi/p)|²/(mp)≥0, Ση ŵ(η)=w(0)=1 and Ew=m/p. Write κ=pw/m, a probability density with Eκ=1. In particular Ση |κ̂(η)|=p/m.

For complex F,G,H define Λ_w(F,G,H)=E_{x,d} w(d)F(x)G(x+d)H(x+2d). Fourier inversion and orthogonality give
```
Λ_w(F,G,H) = Ση ŵ(η) Σk F̂(k+η) Ĝ(−2k−η) Ĥ(k).
```
The three affine frequency indices are permutations as functions of k since p is odd. If any one input has Fourier supremum at most s, Cauchy–Schwarz on the other two and Parseval bound the absolute value by s times their normalized spatial L² norms. The factor from the outer sum is exactly 1.

## A real model and the interval endpoints

Let U be the union of the excluded arcs (with the weak endpoint inequality) and let G retain the Fourier coefficients of f in U. Put M=αI+G, h=f−G, so a=M+h. These are real by symmetry. Write s for the maximum of |f̂| off U, taking 0 for an empty complement. For a fixed p it suffices to work under s<α²/(10¹⁴ L). Then ||h||₂≤||f||₂≤√δ, ||a||₂=√δ and ||M||₂≤2√δ. Telescoping the three slots gives
```
|Λ_w(a,a,a)−Λ_w(M,M,M)| ≤ 7δs ≤ (δ³/100)(m/p).
```
Indeed sp/m≤8·10⁻⁵α²≤δ²/700. The averaged function B=a*κ is nonnegative and EB=δ. Fourier inversion and positivity of κ̂ give |(h*κ)(x)|≤sp/m.

For m₀=floor(N/D⁴), one has |U|≤D(1+p/m₀)≤9D⁵. Every ξ∈U satisfies ||Qξ/p||≤Q/(2m₀)≤QD⁴/N. Also |f̂(ξ)|≤2δ≤α. For j∈{0,1,2} and |e|,|k|<m the difference of G at x+jQe and x−Qk has modulus at most 54πmQD⁹α/N. This follows by summing the elementary bound on the character difference at most 2π|je+k|·||Qξ/p||.

Call x bad if the integer radius-2Qm neighborhood of x on the circle crosses either edge where I changes. There are at most 2(4Qm+1)≤12Qm such residues. Their fraction is at most 6·10⁻⁹ since p>2N. At every other x the indicator I agrees at all the compared positions. Averaging with κ and using a=M+h gives
```
|M(x+jQe)−B(x)| ≤ η(x),     η(x) = α/1000 for good x, 2α for bad x.
```
Here 54π/10⁹+8·10⁻⁵ < 1/1000. This estimate treats the actual interval baseline at its discontinuities.

For B≥0 and three real numbers within η≥0 of B, their product is at least B³/8−28η³. If B≥2η, each factor is at least B/2. Otherwise each factor has absolute value at most 3η and B³/8≤η³. Since EB³≥δ³ by convexity, for every |e|<m,
```
E_x M(x)M(x+Qe)M(x+2Qe) ≥ δ³/8 − 28α³(10⁻⁹+8·6·10⁻⁹) ≥ δ³/10.
```
Nonnegativity of w now yields Λ_w(M,M,M)≥δ³m/(10p).

## Removing the diagonal and lifting the step

It follows that p²Λ_w(a,a,a)≥9δ³mp/100. The diagonal contributes δp and δ²m≥312.5, leaving at least δ³mp/24 nonzero weighted frames. All weights are at most 1. Since 2N<p, each cyclic midpoint congruence among members of [1,N] lifts to an integer midpoint equality. Because |Qe|<N and the integer difference is in (−N,N), it also equals Qe as an integer, including its sign. Therefore T≥δ³mp/24≥α³N²/(768·10⁹ L), which implies the asserted first branch. If that branch fails, the argument applies to every admissible p, giving the stated quantifier on the spectral branch.

The loss of five powers of D from counting U persists. The proof only uses first-order Fourier analysis and does not compare r₄ and r₃ or give their asymptotics.
