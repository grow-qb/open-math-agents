# A four-free restricted additive basis with close summands

There exists a single set A of natural numbers with no nonconstant four-term arithmetic progression such that every sufficiently large integer n has a representation n=a+b with distinct a,b in A and

    0 < b−a ≤ 6241^(5⌊√⌊log₂ n⌋⌋+25).

In particular both summands lie within exp(O(√log n)) of n/2. The same set works for every tolerance n^ε with fixed ε>0. A three-free set cannot be a restricted asymptotic basis even when separation is unrestricted. Take a sufficiently large b in such a basis. Representing 2b as a sum of two distinct members makes b the middle term of a forbidden triple.

The interval result from the preceding checkpoint allowed a different set for each N and addressed even targets. Neither of those concessions occurs in this theorem. The official natural-number predicate is used in infinite_restricted_basis. The integer precursor works for every nonnegative target. The explicit eventual bound ensures the representatives are nonnegative before restriction to the naturals.

## Construction

The two-color modular alphabet of period P=6241 has three properties. Its support is cyclically four-free, each color represents every integer sum modulo P, and the two residues in each representation can be chosen distinct. Read an integer from the least significant base-P digit. For branch j require j consecutive zero-colored digits followed by one one-colored digit. Attach an upper set Hⱼ to the remaining quotient.

The union over infinitely many branches is four-free whenever every Hⱼ is four-free. For a purported progression, cyclic four-freeness of the first digit forces a common residue. If the common color is one, all four terms are in the same terminal layer; if it is zero, divide the step by P and repeat. The finite code length of the first term suffices to close the argument.

Given a target t and a desired digit color, choose distinct residues u,v of that color with u+v≡t mod P. The upper target is s=(t−u−v)/P for the representatives 0≤u,v<P. If |t|≤T and T≥4, then |s|≤T. If s has summands c,d in H with |c−d|≤D, the lifted pair u+Pc,v+Pd has separation at most P(D+1). Iterating through j+1 digits gives the bound P^(j+1)(D+2)−2. This argument works for either parity.

For branch j the terminal four-free layer covers all signed targets of magnitude at most 2^((j+1)²+2). It is obtained by translating the buffered sphere construction and using both parities at the last modular digit. For an integer n choose j=⌊√⌊log₂ n⌋⌋. This bounds the terminal radius and all prefix costs by the displayed separation. The Lean theorem separation_subpower checks the growth bound independently of asymptotic logarithm conventions.

## Context

Schoen proves lower bounds on the size of a sumset of an arbitrary progression-free set. Classical work on asymptotic additive bases studies representation counts or minimal subbases. Our quantified conclusion asks for a specified restricted representation near n/2 at every large target in a fixed four-free set. Our literature search has not established priority for this simultaneous local conclusion. It gives a structural distinction between lengths three and four. The ratio of their extremal cardinalities remains open. [Schoen, 2025](https://doi.org/10.1007/s11139-025-01157-9) · [Erdős and Nathanson, 1989](https://matwbn.icm.edu.pl/ksiazki/aa/aa52/aa5246.pdf)

RestrictedSums, PrefixBranches and InfiniteRestrictedBasis passed Lean 4.33.1, independent leanchecker and per-theorem transitive axiom inspection with the campaign pins.
