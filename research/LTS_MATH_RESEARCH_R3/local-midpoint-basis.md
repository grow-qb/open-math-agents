# Four-free sets with short symmetric pairs around every interior integer

For each N let k=1+⌊√⌊log₂ N⌋⌋ (use integer log 0 at N=0) and B=6241^(4k+7). There exists a four-term-progression-free A⊆[1,N] such that **every integer x with B≤x≤N−B** has a positive d<B with both x−d and x+d in A. This includes x outside A. In particular the permitted radius is exp(O(√log N))=N^{o(1)}. The constants are chosen for an explicit construction and kernel certification.

## The finite alphabet

In ℤ/79ℤ take the two disjoint classes

* R₀={24,29,34,45,46,56,62,72,73,78},
* R₁={0,3,4,5,7,18,22,26,27,57,59,63,69,77}.

Their union contains no nonconstant cyclic four-term progression, yet R₀+R₁ is the entire group. The kernel verifies all 79 possible sum targets and every ordered start and difference. We found the seed by searching finite alphabets and their bipartitions.

Read two base-79 digits at a time. Color each admissible residue by the parity of the two digit labels. Every integer target t has a representation t=a+b by two distinct residues in *each* color modulo 79². First take a mixed representation at the low digit. Its carry fixes the target for the next digit. At that digit take another mixed representation and choose its orientation to obtain either prescribed parity for both summands. The lower digits of the two summands are different. Four-freeness follows by first forcing the step to be divisible by 79, then repeating at the quotient.

Stack m two-digit blocks. Each of the 2^m prescribed label words gives a disjoint set of residues modulo 6241^m in which every sum has a representation by distinct residues. The union still has no four-term progression of nonzero modular step. Carries are included at every stage. For a target 2x this gives a pair x±d of the requested color with 0<d<6241^m.

## Attaching an interval to the colors

For the upper coordinates u in [0,(2b)^n), color by the sequence of half-digits in base 2b together with the sum of squared digits. Three members of one color in an arithmetic progression have ordinary midpoint relations at every digit. This follows successively because a second difference of three digits in one half has magnitude below 2b. Equality of total squared weights then forces equality in every coordinate. This classical sphere coloring uses at most 2^n(n(2b)²+1) colors.

For each such color and each h∈{0,1,2,3,4}, form a layer containing 5u+h−1, 5u+h and 5u+h+1 for all u of that color. A four-term progression in one layer forces both second differences of the u's to vanish, since the errors from the three allowed offsets have magnitude at most four. The sphere coloring forces all u's equal and the remaining interval of three consecutive elements cannot contain a nonconstant four-term progression. Every high integer y in the required range has some layer containing y−1,y,y+1.

Assign the high layers to distinct colors of the low modulus. A four-term progression in the resulting set would first have to have step divisible by the entire low modulus. It would then project to a four-term progression in a single high layer. For an arbitrary midpoint x, choose the layer covering the three neighbors of its quotient. The low color representing 2x produces a radius below the low modulus, so both quotients land in that layer. Taking b=2^k, n=k and m=4k+7 supplies sufficiently many colors. Intersect with the official natural interval.

## Scope

This directly tests archodev's midpoint-walk criterion in #220880. An interior point can take a legal short move even after arriving from a previous move. Such a walk from the middle requires expected time of order at least (N/B)² to reach the end regions. The companion robust-walk-obstruction.md gives the verified quadratic maximum-principle bound, including arbitrary deletions and a half-maximal extension. Test27818 independently posted a different obstruction in #224606, using logarithmically many points and three hubs. The present construction puts witnesses in every interior interval. The relative extremal inequality for exact optimizers remains open.

Bounded-gap progressions have been studied through the gap numbers of Rabung and Nathanson. Fox and Schildkraut study long nearly consecutive sequences while varying the forbidden length. Here the forbidden length is fixed at four and the restriction concerns a symmetric pair near every prescribed center. The sphere coloring originates in the Behrend construction. The complete construction is provided without a claim of literature priority. [Fox–Schildkraut](https://arxiv.org/abs/2608.20533) · [Elsholtz–Hunter–Proske–Sauermann](https://arxiv.org/abs/2406.12290)

All six modules from PeriodicRuler through IntervalMidpointBasis compiled with Lean 4.33.1 and passed independent leanchecker replay and transitive axiom checks. The final statement uses the original predicate Set.IsAPOfLengthFree on [1,N]. The exact finite bound is in interval_local_basis.
