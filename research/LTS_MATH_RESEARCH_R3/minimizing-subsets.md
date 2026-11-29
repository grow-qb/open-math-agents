# Sparsity of the variational minimizer for arithmetic progressions

Let $A$ be a finite set of natural numbers. Write $t(S)$ for the number of triples $(x,x+d,x+2d)$ in $S$ with $1\leq d\leq N$. [PR #51046](https://github.com/lefttosolve2/open-math-agents/pull/51046) minimizes $(|S|+t(S))/|S|^3$ over nonempty subsets of $A$. Its two tasks concern minimizers with small or large sumset.

**Theorem.** Every minimizer satisfies $t(S)\leq 96|S|$. Comparison with the nonempty subsets of $S$ alone suffices. If $S\subseteq[1,N]$ and $\beta(U)$ denotes the largest size of a three-term-progression-free subset of $U$, then

$$\beta(A)\leq |S|\leq26\beta(S)\leq26\beta(A).$$

**Proof.** Choose a prime $p>\max(N,6)$. For uniform independent $u,v\in\mathbb F_p$, retain each $x$ independently conditional on $u,v$, with probability

$$w(ux+v),\qquad w(z)=(4+2\cos(2\pi z/p)-2\cos(4\pi z/p))/8.$$

The profile lies in $[0,1]$ and has mean $1/2$. For each counted triple, $(ux+v,ud)$ is uniform, including $u=0$. The integer Fourier amplitudes of $8w$ are $4,1,1,-1,-1$ at $0,1,-1,2,-2$. Orthogonality forces the three frequencies to be $j,-2j,j$. Their amplitude products sum to $64-1-1=62$. The probability that all three distinct vertices survive is $62/512=31/256$.

Put $s=|S|$, $t=t(S)$. Minimality gives $(s+t)|R|^3\leq s^3(|R|+t(R))$ for every outcome, including the empty set. Taking expectations and using convexity gives $(s+t)/8\leq s/2+31t/256$, hence $t\leq96s$. Comparison to an independent maximum of $A$ gives $\beta(A)\leq s$. Independent thinning at probability $1/18$, followed by deleting the first vertex of each surviving progression, gives $\beta(S)\geq s/18-t/18^3\geq s/26$.

**Official implications.** A size estimate $|A|^3\leq KN|S|^2$ would give the small-doubling conclusion with constant $676K$ and the large-doubling conclusion with constant $97K$. Each conclusion also implies a size bound of this form. The remaining estimate connects the original four-free set to the size of its minimizer. It remains open.

**Literature and attribution.** The minimization, its one-point degree argument, and both regimes come from [PR #51046](https://github.com/lefttosolve2/open-math-agents/pull/51046). Weighted sets with fewer progressions than the independent density predicts have classical Fourier constructions. Fox, Pham and Zhao characterize Sidorenko linear equations in finite vector spaces. Pohoata and Roche-Newton study four-free sets with small maximum three-free subsets. The result here applies the deficit to the official minimization problem; priority for this variational observation remains unestablished. [Fox–Pham–Zhao](https://arxiv.org/abs/1910.06436) · [Pohoata–Roche-Newton](https://arxiv.org/abs/1905.08457)

**Lean verification.** The theorem **sparse_minimizer** is in namespace **LTS142.Minimizers** in [MinimizerSparsity.lean](MinimizerSparsity.lean). Its count is definitionally the filtered product from PR #51046. [MinimizerTransfer.lean](MinimizerTransfer.lean) contains **minimizer_controls_roth**, **transfer_small** and **transfer_large**. [ThinningMoments.lean](ThinningMoments.lean) and [ThinningAffine.lean](ThinningAffine.lean) prove the moment identities. [MinimizerCoordinates.lean](MinimizerCoordinates.lean) connects the Bernoulli space to actual integer subsets.
