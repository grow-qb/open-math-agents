# Fully coordinate-symmetric progression-free families

Fix a prime p. A family of words of length n over F_p is symmetric if every permutation of the coordinates preserves membership. A type specifies the number of occurrences of each symbol. Every symmetric family is a union of complete types.

## Upper bounds allowing arbitrary unions of types

For k=3 take h=floor((p+1)/2), p≥3. For k=4 take h=floor((3p+1)/4), p≥5. There is a constant M depending on p and k such that every symmetric k-AP-free family A satisfies

    |A| ≤ (p+1)^h · h^n · (n+1)^(pM).

These are genuine progressions with distinct vector points. The theorem applies even if the set contains many types with different frequencies. The three-term exponential base is sharp by the half-interval construction of Elsholtz and Pach. The upper bounds above have passed Lean, leanchecker and the individual transitive axiom checks. The lower-bound comparison in this checkpoint invokes published mathematics.

If |D|>(p+1)/2, every x in D has two distinct symmetric neighbors x−d,x+d in D. For four terms the hypothesis 4|F_p∖D|+1<p permits the five symbols x−2d,x−d,x,x+d,x+2d. In the latter case take both orientations of each of the two consecutive four-term progressions. The signed difference of the outer-role and inner-role marginals is a unit mass at each far endpoint minus two units at x. For three terms the two orientations alone give the same identity with endpoints x±d.

Start with two chips per symbol in D. Fire any symbol with at least two chips, passing one to each endpoint. Some nonempty finite sequence repeats a configuration because the total number of chips is fixed. The resulting multiset of nonconstant rows has equal marginals in every role. Adding constant coordinates embeds it into every type whose frequencies dominate those marginals. Maximizing the required multiplicity over the finitely many dense alphabets gives M. Every word in a symmetric free family has at most h letters occurring at least M times. Encode these letters in h optional slots, an h-ary word, and M optional coordinate positions for each rare symbol. This gives the displayed count.

## Stronger restrictions on directions

For every 2≤k≤p, alphabet D of size at least two, and forbidden step set Z containing zero, a separate sufficient condition is

    k |Z| + (k−1)² |F_p∖D| < p.

Under this condition there is a word-array of k-term progressions with exactly uniform frequencies on D at every role and with every coordinate step outside Z. The proof pads a centered linear discrepancy table off D, probes all affine lines through its most deficient cell, and obtains a bounded integer walk of squared discrepancy. A repeated state closes the array. No diagonal padding is used in this stronger direction-restricted conclusion.

## Scope and related work

These theorems concern coordinate-symmetric finite-field families. The integer functions in Erdős 142 allow arbitrary subsets of [1,N]. Elsholtz, Klahn and Lipnik already characterized balanced digit admissibility by nonnegative integer relations and gave digit lower bounds. Elsholtz and Pach constructed the three-term half alphabet. Neither the underlying integer feasibility criterion nor the half-alphabet construction originates here. Priority of the upper bounds for arbitrary symmetric unions remains under investigation. [Elsholtz–Pach](https://doi.org/10.1007/s10623-020-00769-0) · [Elsholtz–Klahn–Lipnik](https://doi.org/10.1007/s10623-022-01145-w) · [Elsholtz–Lipnik on affine caps](https://arxiv.org/abs/2211.09772)
