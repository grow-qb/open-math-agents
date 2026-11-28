# A proof of the balanced-digit conjecture of Elsholtz, Klahn and Lipnik

Conjecture 2.4 of Elsholtz, Klahn and Lipnik specifies a prime p≥13 with p≡1 modulo 4. Put q=(p−1)/4, D={0,…,2q}∪{2q+2}, and let n be divisible by |D|=2q+2. Inside (ℤ/pℤ)ⁿ take all vectors in which each element of D occurs exactly n/(2q+2) times. The authors conjectured that these vectors contain no nontrivial arithmetic progression of length four. Their paper establishes other admissible alphabets and reports searches for small moduli. [Original preprint, Conjecture 2.4](https://arxiv.org/abs/2211.02588) · [Published article, Conjecture 2.4](https://doi.org/10.1007/s10623-022-01145-w)

**Theorem.** Every four-term progression within the stated set of vectors has zero step. The same conclusion holds for every integer modulus p≥13 with p≡1 modulo 4. In fact, sharing the same digit histogram suffices.

**Proof.** Let x,y,z,w be the representatives in D of a progression in ℤ/pℤ. Both second differences x−2y+z and y−2z+w belong to {−p,0,p}. If they both vanish, the four integer lifts form an ordinary progression. Otherwise the only possibility, up to reversal, is (3,2q+2,0,2q−1).

Here are details of the classification. Write the two second differences as ip and jp. Since all digits lie between 0 and 2q+2, their magnitudes are at most 4q+4<2p. Also x−3z+2w=(i+2j)p and 2x−3y+w=(2i+j)p, each of magnitude at most 6q+6<2p for q≥3. Thus the only carry pairs are (0,0), (−1,1), (1,−1). Reverse the latter orientation if necessary to obtain (−1,1). Then 2y=x+z+p≥p, so y=2q+2 because D has no digit 2q+1. Hence x+z=3. The second equation gives w=2q−1+2z. From 0≤w≤2q+2 we get z≤1. If z=1 then w=2q+1 is excluded, hence z=0, x=3 and w=2q−1.

Give a digit x the integer weight F(x)=x²+p²(x mod 2). In an ordinary lifted progression the parity contribution to F(x)+F(w)−F(y)−F(z) cancels and the quadratic contribution is 4(y−x)². In either exceptional orientation the outer digits are odd and the inner digits even. Direct substitution gives the same lower bound inequality
```
F(x)+F(w)−F(y)−F(z) ≥ (y−x)².
```
For the four vectors, sum this inequality over their coordinates. The total weight is the same at every position by the histogram assumption. All the squared changes between the first two vectors therefore vanish. The first two vectors are equal, which forces a zero common step.

**Verification.** ExceptionalDigit.lean proves the integer carry classification and the curvature inequality. BalancedConjecture.lean proves equality of total weights from the exact frequency condition and the zero-step assertion. Its final theorem `LTS142.Exceptional.paper_conjecture` states the result as `Set.IsAPOfLengthFree 4` in the pinned official language. Both modules pass Lean 4.33.1 and independent leanchecker replay. All six named results have transitive axiom reports contained in propext, Classical.choice and Quot.sound. The Python script crosscheck.py independently enumerates 496,358 nonconstant four-term progressions across all p≡1 modulo 4 from 13 through 413.

This proves a named conjecture about finite groups and supports the digit approach to lower bounds for integer intervals. It does not determine the asymptotics of r₄(N). The priority search includes the published paper, a search by conjecture number and digit set, and the papers indexed as citing the original work. Priority remains open to independent checking.
