# Every four-free interval maximizer through length 74

The census contains 15,221 sets across N=1,…,74, counting reflected sets separately. For each exactly maximum four-free A⊆[1,N] it records the number T of positive-step three-progressions, the largest size α₃(A) of a three-free subset, and the mean and largest value of the least midpoint Bellman potential. Numerical discovery of a policy is followed by an exact rational certificate at every vertex.

For every length 24≤N≤74 **no** maximum four-free set contains a three-free subset of size r₃(N). The property is already absent at lengths 13, 14 and 15, but reappears later at 16–20, 22 and 23. At N=54 the four-free maximum is unique. It has 28 points, 88 triples, α₃=14 against r₃(54)=18, and mean lifetime 122/5. At N=63 there are 4,267 maximum sets of size 30. Their triple counts span 55–102, their largest three-free subsets span 15–18 while r₃(63)=20, and their mean lifetimes span 638071/136800 through 751702/22875. At N=74 the 52 maximum sets have size 35 and α₃ ranges from 17 to 19 against r₃(74)=22. These finite distinctions do not establish an asymptotic separation.

## Evidence and scope

The four-free enumerator derives each next maximum from the two possibilities r₄(n−1) and r₄(n−1)+1. Its branch bounds count available vertices, use exact capacities of short disjoint blocks, or use already established smaller interval maxima. It uses no input table of maxima. A separate run using the tabulated r₄ values reproduced the identical list byte for byte. A literal enumeration of all 2ⁿ subsets through n=20 independently reproduced the full maximum families. The published r₃ values used for the comparison come from OEIS A003002 and also passed the all-subsets check through 20. The standard r₄ table agrees throughout. [Three-free sizes](https://oeis.org/A003002) · [Four-free sizes](https://oeis.org/A003003)

For α₃ the first search hits every triple by branching on a member of a surviving edge. The second search visits vertices in increasing order and tries to extend a partially selected set to size α₃+1. These two independent exact algorithms agreed on all 15,221 upper bounds. The output stores a lower-bound witness in every case. All triple counts and all four-free witnesses were checked afresh by direct arithmetic.

For the lifetime, terminal vertices have value zero. Every other value equals one plus the largest average of a symmetric neighboring pair. These equations identify the least supersolution: for any admissible U and certified V, minimize U−V, breaking ties at the smallest vertex. A negative minimum is impossible at a terminal vertex. At an interior minimizer, both neighbors of a maximizing pair would have the same minimum, including the smaller neighbor, a contradiction. The read-only certificate checker validates all of these identities with rational arithmetic and recomputes every summary column. It uses Python's standard library. The data census and its exhaustive searches are computational evidence; they have not been replayed in the Lean kernel.

## Reproduction

Check the supplied per-vertex certificates and all lower-bound witnesses:

```sh
python3 read_certificates.py extremizer-certificates.tsv.gz census-summary.tsv
```

To regenerate the census in a scratch directory with the sources on the path shown below, fetch the two OEIS text tables from their linked entries. The C++ sources need C++20 and an unsigned 128-bit integer type. The lifetime generator uses NumPy and SymPy. The tabular files produced by the commands can be inspected directly.

```sh
g++ -O3 -std=c++20 extremizer_profiles.cpp -o census
g++ -O3 -std=c++20 contained_three_sets.cpp -o extract
g++ -O3 -std=c++20 verify_extractions.cpp -o verify
./census 74 sets.tsv > profiles.tsv
./extract < sets.tsv > extractions.tsv
./verify < extractions.tsv
OPENBLAS_NUM_THREADS=1 python3 midpoint_profiles.py sets.tsv --last 74 --certificates vertices.tsv.gz > walks.tsv
python3 census_audit.py sets.tsv extractions.tsv b003002.txt b003003.txt walks.tsv --out summary.tsv
cmp summary.tsv census-summary.tsv
```

The sorted enumeration file sets.tsv had SHA-256 bde3f63654a9109c7d8d345b9cfa93cac866261dc3e9fed85cbca891ff5419b1. The compressed certificate file has no header; its four tab-separated fields are N, increasing vertices, an optimal three-free subset, and the list of rational potential values in vertex order.
