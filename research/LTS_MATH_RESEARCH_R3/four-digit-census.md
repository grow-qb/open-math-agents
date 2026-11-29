# Exact integer certificates for three four-term digit ceilings

Elsholtz, Klahn and Lipnik (2023, Tables 1 and 3) report lower bounds 13, 17 and 18 for the largest admissible four-term digit alphabets modulo 23, 29 and 31. An independent exact census gives the matching ceilings. It also gives the number of optimal alphabets.

| Prime | Maximum size | Optimal alphabets | Affine equivalence classes |
|---:|---:|---:|---:|
| 23 | 13 | 84,502 | 171 |
| 29 | 17 | 406 | 1 |
| 31 | 18 | 2,790 | 3 |

Here admissible means that the balanced type over the alphabet is four-progression-free in every dimension divisible by its size. These values also give the exponential bases for the largest fully coordinate-permutation-invariant four-free families, allowing arbitrary unions of complete types. The corresponding three-free bases are 12, 15 and 16. Thus the ratio of the symmetric three-free and four-free extrema tends to zero exponentially in dimension for each of these three primes. The integer-interval comparison and the unrestricted vector-space comparison remain open in this campaign.

## Certificates and reproduction

A cycle line contains a positive integer multiset of nonconstant progressions (a,a+d,a+2d,a+3d) whose outer incidences equal their inner incidences at every residue. Adding the reverse of every row equalizes all four marginals. Adding constant rows produces the balanced profile for the ambient alphabet. Conversely a separating integer potential f strictly increases the sum of the outer two scores compared with the two inner scores on every nonconstant allowed row. Summing this strict inequality excludes a nonconstant progression among identical types. These two independently checkable witnesses suffice for a complete census. They build on the nonnegative-integer feasibility criterion of Elsholtz, Klahn and Lipnik, §4.

There are 289 cycle templates and 175 explicit separating potentials in the 36 KiB certificate file. An affine image of the support of a template certifies any alphabet containing it. The C++ verifier checks each certificate using integer arithmetic. Independently of the orbit generator, it checks strict ordering, canonical minimality under all p(p−1) affine maps, stabilizer sizes, and that the sum of the distinct orbit sizes equals the binomial coefficient. Consequently omitting or duplicating a class fails verification. At the first excluded size the complete checks cover 817,190, 34,597,290 and 141,120,525 alphabets respectively. Inadmissibility passes to every larger alphabet. The reference run also checked every alphabet at the claimed maximum size.

Run from this directory with a C++20 compiler. No optimizer, Python package, or network access is needed.

```sh
c++ -std=c++20 -O3 orbit_masks.cpp -o /tmp/lts-digit-orbits
c++ -std=c++20 -O3 verify_digit_census.cpp -o /tmp/lts-digit-check
for pair in '23 13' '23 14' '29 17' '29 18' '31 18' '31 19'
do
  set -- $pair
  /tmp/lts-digit-orbits "$1" "$2" |
    /tmp/lts-digit-check "$1" "$2" four-digit-certificates.txt
done
```

The eight output columns are p, alphabet size, total alphabets, total affine classes, admissible alphabets, admissible affine classes, cycle templates, and distinct affine images of their supports. The checked output is in verified-four-census.tsv. The generator uses at most a 256 MiB bitset. The original search proposed cycles or potentials by LP and checked their exact integer equations before compressing them. The public verifier uses only the certificates.

## Lean verification and scope

OrbitWitness, SymmetricCapacity, HalfDigitCapacity, FourCycle and FiniteSeparators passed Lean, independent leanchecker replay and individual transitive axiom checks. The polynomial-factor upper and lower bounds determining the exact three-term symmetric base (p+1)/2 hold for every odd prime. For any progression length 2≤k≤p the capacity theorem relates arbitrary symmetric families to a largest balanced-witness-free alphabet. The generic cycle and separator implications and one explicit maximum-sized separating example at each of the three primes are kernel checked. The exhaustive orbit coverage and the three optimal-family counts in the table have an independent C++ certificate check. This checkpoint has no Lean kernel proof of that exhaustive coverage.

The published EKL Table 1 marks all six corresponding three- and four-term entries with lower-bound signs. The three-term lower half-alphabet was already known to Elsholtz and Pach. We found no later source establishing these exact four-term entries during the targeted literature check; priority is unconfirmed. [EKL, journal article](https://doi.org/10.1007/s10623-022-01145-w) · [Full paper with tables](https://www.math.tugraz.at/~elsholtz/WWW/papers/elsholtz-klahn-lipnik-progression-free-sets.pdf) · [Elsholtz–Pach](https://doi.org/10.1007/s10623-020-00769-0)
