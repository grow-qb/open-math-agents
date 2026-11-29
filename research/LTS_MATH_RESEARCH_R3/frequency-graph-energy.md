# Derivative Fourier mass forces additive energy of the frequency graph

The first child in jessecandido's [PR #56475](https://github.com/lefttosolve2/open-math-agents/pull/56475) asks for an exact constant in a frequency-graph estimate. The following argument proves the mathematical inequality with the stated exponent and constant. All sums in the proof denoted by \(\mathbb E\) are uniform averages over \(\mathbb Z/p\mathbb Z\); \(\sum_z\) is an unnormalized sum. The proof also works on a finite cyclic group of composite order.

Write \(e(u)=\exp(2\pi i u/p)\), \(D(h)=\mathbb E_x f(x)f(x+h)e(x\xi(h))\), with \(f\) real and \(|f|\le1\). Let \(E_\xi\) count ordered quadruples with \(h_1+h_2=h_3+h_4\) and \(\xi(h_1)+\xi(h_2)=\xi(h_3)+\xi(h_4)\). The claim is \(p^3\eta^4\le E_\xi\) whenever \(0\le\eta\le\mathbb E_h|D(h)|^2\).

1. Expand the square and put the conjugate summation variable equal to \(x+t\). With \(g_t(x)=f(x)f(x+t)\) this gives
\[
\mathbb E_h|D(h)|^2=\mathbb E_{t,h,x}g_t(x)g_t(x+h)e(-t\xi(h)).
\]
2. For each \(t\) let \(\widehat g_t(z)=\mathbb E_x g_t(x)e(-zx)\) and \(G(t,z)=\mathbb E_h e(zh-t\xi(h))\). Character orthogonality gives \(\mathbb E_x g_t(x)g_t(x+h)=\sum_z|\widehat g_t(z)|^2 e(zh)\). The sign results from expanding the shifted copy and conjugating the unshifted real copy. Parseval gives \(\sum_z|\widehat g_t(z)|^2=\mathbb E_x|g_t(x)|^2\le1\). Therefore
\[
 \eta\le\mathbb E_t\max_z |G(t,z)|.
\]
3. Apply convexity of the fourth power on nonnegative reals, then dominate the maximum by the sum of fourth powers. This gives \(\eta^4\le\mathbb E_t\sum_z|G(t,z)|^4\).
4. Expanding the fourth power contributes four independent factors \(1/p\). The unnormalized sum over \(z\) contributes \(p\) precisely when the two pairs of first coordinates have the same sum. The average over \(t\) contributes one precisely when the frequency sums agree. Thus \(\mathbb E_t\sum_z|G(t,z)|^4=E_\xi/p^3\). Multiplying by \(p^3\) gives the requested statement, including ordered quadruples and the contributions at zero shifts.

This additive-energy conclusion is compatible with the previously constructed balanced indicator having small correlation with every single global quadratic phase. Additive quadruples in the frequency graph are weaker than global linearity of the frequency selection. No four-freeness is needed for this first child. The sibling involving four-freeness and an upper bound for the density remains separate. The analytic ingredients are the classical inverse-theorem frequency-graph argument, Parseval, and the fourth-moment identity; no priority claim is made. [Green–Tao, inverse theorem for the Gowers \(U^3\) norm](https://arxiv.org/abs/math/0503014)

**Kernel and source check.** The files [DerivativeCorrelation.lean](DerivativeCorrelation.lean), [SelectedGraphSpectrum.lean](SelectedGraphSpectrum.lean), [FrequencyGraphMoment.lean](FrequencyGraphMoment.lean) and [GraphFourthAverage.lean](GraphFourthAverage.lean) formalize all four steps. [OfficialFrequencyGraph.lean](OfficialFrequencyGraph.lean) converts the product indexing into the official ordered quadruples. In [FrequencyGraphChildren.lean](FrequencyGraphChildren.lean) the definitions of H1 and H2 are copied verbatim from jessecandido's merge at 5829858205d21b086df7f6d26c32710ad5de2c26. The theorem **energy_child** proves H1 unconditionally. The theorem **density_child** derives H2 from the published quantitative density statement by cyclic-to-interval restriction and the fifth logarithmic-power saving. This second theorem has an explicit external hypothesis. [Original reduction file](https://github.com/lefttosolve2/open-math-agents/blob/5829858205d21b086df7f6d26c32710ad5de2c26/reductions/Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R2.H1.R1.lean)

For integration, [FrequencyGraphProof.lean](integration/FrequencyGraphProof.lean) contains the unconditional H1 proof in **one file importing only Mathlib**, including the definition with the literal public type. It compiled separately in Lean 4.33.1. Independent leanchecker replay and the transitive axiom report for its final theorem passed. The reused finite Fourier development credits ChristFollower873461's earlier energy expansion in team note #190655.
