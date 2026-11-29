# Every finite graph at a near-maximal three-free set

Let rₖ(N) denote the true largest size of a k-term progression-free subset of [1,N], using nonzero integer common differences. Given any finite simple graph G and any K≥1, for every sufficiently large N there is a three-free A⊆[1,N] of size at least (1−1/K)r₃(N), together with distinct points v₁,…,vₙ outside A in the same interval. For every subset S of vertices, A∪{vᵢ:i∈S} is four-free exactly when S is independent in G. All extensions are tested against the same A. In particular, arbitrarily many individually legal candidate points may be pairwise incompatible, even arbitrarily close to the true optimum. The graph describes the designated candidate points. Other points in the interval can have different behavior.

## Integer construction

Represent vᵢ by the coordinate vector eᵢ. Orient each edge i<j and place its two continuation vectors 2eⱼ−eᵢ, 3eⱼ−2eᵢ in the base. Sorting by the highest nonzero coordinate and its coefficient classifies every nonconstant four-term progression that can be formed from these rows and any chosen vertices. It consists of exactly the two endpoints and the two continuation rows of a single edge. The base itself is three-free. A grid-avoidance induction chooses an integer functional preserving every midpoint equation between the rows, putting the entire model in [1,135n⁶+1].

## Same-interval planting

For arbitrary A⊆[1,N], P⊆[1,L], L≤N, and k≥3 there is a translate t≤N−L and B⊆A satisfying

    (N−L+1)(|A|−|B|) ≤ |A||P|(1+k³(|A|+|P|)).

The sets B and t+P are disjoint. Simultaneously for every Q⊆P and every length 3≤l≤k, the union B∪(t+Q) is l-free exactly when B and Q are individually l-free. The estimate counts incidences of deleted points and translations. A mixed progression has two terms of one color and one of the other. Specifying their indices and the monochromatic pair determines the prospective translation or the prospective third term. Averaging over all allowed translations gives the displayed bound.

Applying this statement to a fixed graph model and any actual maximizer for r₃(N), Roth's theorem in Mathlib gives relative deletion o(1). The model uses at most 3n² points. More generally every fixed k-free pattern occurs in some asymptotically maximizing k-free family whenever rₖ(N)=o(N). This is an obstruction to extracting structural restrictions solely from near maximality. The theorem does not give a comparison of the full extrema r₄ and r₃ by an unbounded factor.

## Verification and context

The ten Lean files from ExtensionRows through NearMaxExtensions use the official interval definitions. The final theorem is eventual_near_max_extensions. The proofs use the pinned Mathlib theorem rothNumberNat_isLittleO_id. These constructions differ from the graph-realization question for an entire induced arithmetic-progression hypergraph as the base encodes the edges and only designated extension points are queried. No priority claim is made.
