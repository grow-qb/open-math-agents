# Extracting a three-free subset from a restricted sumset

Let A be a finite four-term-progression-free subset of the integers. Let β be the greatest size of a three-free subset of A. For any finite integer sets B and C, let e count ordered pairs (u,v)∈B×C with u+v∈A, and let m=|B||C|−e. Then

    e² ≤ |A| β (e + 2m min(|B|,|C|)).

In particular, if B+C⊆A, then |B||C|≤|A|β. The empty case follows directly. StableRectangles.lean uses any positive upper bound for the cardinalities of three-free subsets of A, so its strongest application takes their maximum.

For s∈A take T={u∈B : s−u∈C}. Join distinct u,v∈T when both s+u−v and s+v−u belong to A. Any clique W has s+W−W⊆A. A triple x,x+d,x+2d in W would force s−d,s,s+d,s+2d in A. Thus W is three-free and a translate of W is contained in A. Turán’s theorem bounds |T|² by β times the number of ordered nonedges, including the diagonal. Each orientation of a missing difference contributes at most once. In the sum over s, the pair (u,s−v) is a missing pair in B×C and its possible partners inject separately into B and into C. Cauchy–Schwarz completes the estimate.

This addresses the structured-sumset case of test27818’s energy proposal in team notes #244751 and #248644. The Balog–Szemerédi–Gowers theorem gives small doubling of a large subset. The number of pairs missing a specified four-free sumset remains uncontrolled. The general energy inequality and the assigned relative comparison are open. The exact-extremizer and exhaustive finite energy tests appear in strict-gap.md. Pohoata and Roche-Newton give separate examples and extraction bounds in terms of arithmetic progressions and energy. No priority claim is made for this rectangle formulation. [Pohoata–Roche-Newton](https://arxiv.org/abs/1905.08457)
