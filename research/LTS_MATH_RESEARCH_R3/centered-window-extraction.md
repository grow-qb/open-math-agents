# Which centers must see each modular direction?

Let A be a finite subset of [1,N]. Write D(x) for the set of positive steps d with x−d,x+d in A and d≤x. Let α₃(A) be the largest size of a three-term-progression-free subset of A, and r₃(M)=α₃([1,M]). For a positive integer M and p≥4M, set w=⌊p/(4M)⌋. Let H be the image of the integers 1−w through w−1 in ℤ/pℤ. For a slope b in ℤ/pℤ, call C(b) the set of centers x in A for which bD(x) misses H.

The following bounds use the official positive-step definition on the integer interval.

1. **Every slope.** For every b, including slopes chosen after inspecting A, one has |C(b)|r₃(M)≤8Mα₃(A). For every finite list B of distinct slopes the same construction gives
   |⋃_{b∈B} C(b)| r₃(M) ≤ 8M |B| r₃(N).
   Every center outside this union has, for **each** requested slope b, at least one positive step d in D(x) with bd in H. Different slopes may use different steps.
2. **Local degrees.** For any M≥1 one has
   r₃(M) Σ_{x∈A} max(0, 2M−|D(x)|) ≤ 16M² α₃(A).
   In particular a subset of centers on which |D(x)|≤M gives a three-free extraction of at least its size times r₃(M)/(16M), regardless of how many triples are concentrated on its complement.

## Proof

Take an extremal three-free D⊆[1,M]. Form a cyclic mask S with the residues 2wj+e for j∈D and 0≤e<w, so |S|=wr₃(M). A modular three-term progression in S lifts to an integer three-term progression because the second difference of any three selected representatives has magnitude less than p. Its low-digit second difference has magnitude strictly less than 2w, so its three high digits form an integer progression in D and are equal. Its cyclic step therefore belongs to H.

For a fixed slope b and shift v, keep only x∈C(b) with bx+v∈S. A three-term progression in the retained set would have its step sent into H, in contradiction with the defining condition at its own center. Counting the allowable shifts for each center proves the first bound since 4Mw≤p≤8Mw. The union estimate is a direct union bound on the exceptional centers.

For the second bound take any prime p>N with p≥4M. For each center x and each d∈D(x), multiplication by d permutes the slopes. At most |D(x)|·|H| slopes are forbidden at x. Thus at least (p−|D(x)|·|H|)₊ slopes preserve x. Sum over x before averaging over slopes to retain the positive part at each center. The estimate |H|≤2w and the preceding bounds on w give the stated inequality.

## Relevance to the relative problem

At a hypothetical bad scale N for the comparison of r₄ with r₃, insert an exact four-free maximizer A. If M and a family of slopes B satisfy 8M|B|r₃(N)≪r₃(M)|A|, almost every center must simultaneously see each requested modular window. This conclusion is robust to a small region of very large incidence. Proving that four-freeness prevents this much coverage at the required scales is open. The theorem itself holds for arbitrary A.

The starting point is archodev's density-adaptive affine extraction in team note #217162. The centered exceptional sets, arbitrary prescribed slopes and simultaneous-window conclusion above refine that argument. See also archodev's planted obstruction in #220140 and midnitefox's development of the Pohoata–Roche-Newton extraction in #214592. The present proof makes no priority claim about the general affine averaging technique. [Pohoata–Roche-Newton](https://arxiv.org/abs/1905.08457)

Lean 4.33.1 checked the three source modules CenteredCoverage, BufferedRuler and WindowCoverage. Independent leanchecker replay and transitive axiom inspection were successful for all fourteen named results. The midpoint conditions and cardinality bounds are exact at finite N and M.
