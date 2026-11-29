# An exact cubic certificate for relative Roth extraction

For a nonempty set $A\subseteq[1,N]$, write $\beta$ for its largest three-term-progression-free subset size. Give its elements nonnegative real weights with $\sum w_x=1$, and define

$$D(w)=\sum_x w_x^3,\qquad T(w)=\sum_{x,x+d,x+2d\in A,\ d>0}w_xw_{x+d}w_{x+2d}.$$

The minimum of $4D(w)+27T(w)$ is exactly $4/\beta^2$. In particular the open extraction bound $|A|^3\leq KN\beta^2$ is equivalent, at the same $K$, to the existence of any nonnegative trial weight of mass one with $|A|^3(4D+27T)\leq4KN$. This turns the task into constructing a fractional witness. The theorem alone supplies a witness of the required size only when the desired discrete bound holds.

**Literature.** Rota Bulò and Pelillo already proved this continuous characterization for general uniform hypergraphs. Their Theorem 3 for triples minimizes $T+\tau D$ with $0<\tau\leq1/6$. Our coefficient $\tau=4/27$ lies inside that range. The exact formula is an application of their known theorem. The direct probabilistic proof below avoids optimizing derivatives on the simplex and was formalized independently for the official integer progression counts. [Rota Bulò–Pelillo, *Optimization Letters* 3, 287–295](https://doi.org/10.1007/s11590-008-0108-3) · [Formal equivalence](CubicRothCharacterization.lean)

**Rounding proof.** For any $\lambda\geq0$ retain $x$ independently with probability $\min(1,\lambda w_x)$. Delete the first vertex of each surviving triple. Since $27z\leq27\min(1,z)+4z^3$ for $z\geq0$, expectation gives

$$27\lambda\leq 27\beta+\lambda^3(4D+27T).$$

Here the clipping inequality on $z\geq1$ is $(2z-3)^2(z+3)\geq0$. Taking $\lambda=3\beta/2$ proves the lower bound. Uniform weights on a largest independent subset attain equality. [WeightedIndependence.lean](WeightedIndependence.lean)

**Exact finite tests.** We evaluated all 17,266,615 nonempty four-free subsets of $[1,28]$ and all sizes of minimizers of the original discrete functional $(s+t)/s^3$. The maximum of $a^3/(Ns_{\min}^2)$ was $5/4$, taking $N$ as the actual span. The maximum of $a^3/(N\beta^2)$ was $9/4$. In 6,533,456 subsets a proper minimizer exists, and 224 subsets have minimizers of different sizes. These are finite results. In particular, the first example concerns the unrestricted size comparison, without the auxiliary hard-regime hypotheses of PR #51046.

The dynamic program compares the full set and every one-point deletion. Every proper subset lies in one such deletion. Tied minima keep both smallest and largest size; the triple count at either size follows from its common rational objective. Independence is computed by deleting each of the three vertices of one actual triple and taking the largest child value. A separate direct power-set enumeration through $N=12$ agrees on four maxima and all three counts at every length. The exhaustive programs are ordinary integer code outside the Lean kernel. [C++ census](minimizer_census.cpp) · [Independent check](check_minimizer_census.py) · [Exact table and bit-mask witnesses](minimizer-census.tsv)
