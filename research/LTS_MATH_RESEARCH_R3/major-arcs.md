# Fourier tests on intervals supporting exact extremizers

Write \(r_k(N)\) for the maximum size of a \(k\)-term-progression-free subset of \([1,N]\). For \(A\subset[1,X]\) put
\[
 F_A(\theta)=\sum_{x\in A}e^{i\theta x}
 -\frac{|A|}{X}\sum_{1\le x\le X}e^{i\theta x}.
\]
The angle is in radians. The same length in the results below works for **every** exact three-free and four-free maximizer and every indicated frequency.

**Two equivalences.** Prescribe positive integers \(H,W,P\). There exists \(B\), depending only on these parameters, such that each interval of lengths \([N,2^B N]\), \(N\ge1\), contains an \(X\) at which every such maximizer satisfies
\[
 P|F_A(2\pi u/d+r)|\le6|A|\quad(1\le d\le H,\ u\in\mathbb N,\ |r|X\le W).
\]
Consequently \(r_4(N)^3=O(Nr_3(N)^2)\) holds at all lengths if and only if it holds on these Fourier-uniform lengths. The historical \(r_3(N)=o(r_4(N))\) holds if and only if it holds along those lengths. The bounded factor \(2^B\) may be very large. These statements identify a class of exact extremizers on which each comparison is still as hard as the original. [Scale selection and both transfers](MajorArcComparison.lean) · [Conversion to angles and rational denominators](RationalArcTests.lean)

**Growing resolution.** Let \(H\ge1\), \(q=H!\), \(h=2H^2\), \(b=\lfloor 2^h/q\rfloor\), and \(X_j=bq2^j\). In **every** window of \(H^8\) consecutive nonnegative exponents, at most \(144H^7\) are exceptional. At every remaining \(j\), for every exact maximizer for either length \(k=3,4\), the displayed bound holds at \(X_j\) with \(W=P=H\), simultaneously for all the rational centers above. For \(H\le144\) the exceptional-count estimate can be vacuous. Larger \(H\) gives both a vanishing exceptional fraction and vanishing relative Fourier error. This controls prescribed rational arcs. It leaves frequencies outside the arcs and the smaller density-dependent thresholds in the R1 alternative open. [Complete finite statement](MesoscopicMajorArcs.lean)

**Proof.** Partition \([1,bqM]\) into \(b\) consecutive blocks, each split into \(q\) residue classes. Each of the \(bq\) cells has at most \(R=r_k(M)\) points, since rescaling the cell preserves progressions. Let \(D=bqR-|A|\). Any test of absolute value at most one which varies by at most \(\varepsilon\) inside each cell has centered error at most \(2|A|\varepsilon+2D\). A rational character is constant in each residue. Perturbing its angle by \(r\) costs at most \(2|r|qM\) inside a block when \(|r|qM\le1\). This proof includes the zero rational frequency and accounts for centering at the exact density. [Partition](GridQuadrature.lean) · [Centering](BalancedQuadrature.lean) · [Phase estimate](ChartMajorArcs.lean)

For \(M=2^j\), set \(d_k(j)=j\log2-\log r_k(2^j)\). When \(2^{h-1}\le bq\le2^h\), the inequality \(d_k(j+h)-d_k(j)\le1/(4P)\) implies \(PD\le|A|\). This relative deficit estimate requires no exponential factor in \(h\) in the tolerance. Telescoping and the spaced-digit product bound the sum of losses uniformly in the origin of a window. For \(h\le2H^2\) this gives at most \(72H^7\) exceptional indices per length \(k\). Taking their union and using \(d\mid H!\) proves the assertion. Finally, monotonicity and \(r_k(2^B N)\le2^B r_k(N)\) transfer either open comparison from the good lengths to arbitrary \(N\). [Relative deficit](MesoscopicCharts.lean) · [Exceptional counts](GrowingChartWindows.lean)

**Related work.** Morris, Ortega and Rué, Lemma 4.2, obtain smoothness across a particular growing window on an infinite sequence under the stronger Behrend-type exponent below \(1/2\); they use it for supersaturation and counting. They explicitly discuss the borderline \(k=3,4\) obstacle in Section 7. Our window length, error and application differ. The estimate here uses the product lower bound and is uniform in the origin and simultaneous for all exact optimizers. Fourier uniformity for near-extremal Sidon sets is known in a different extremal problem. Scope-wide priority has not been established. [Morris–Ortega–Rué](https://arxiv.org/abs/2607.17746) · [Fourier uniformity of extremal Sidon sets](https://jtnb.centre-mersenne.org/articles/10.5802/jtnb.1239/) · [Fox–Pohoata](https://arxiv.org/abs/1908.09905)
