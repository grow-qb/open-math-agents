# Comparing extremal functions by their large dyadic shortfalls

Let \(a_{k,j}=r_k(2^j)\) and define the nonnegative quantities
\[
 I_{k,j}=2^j/a_{k,j},\qquad
 s_{k,j}=2^j(2a_{k,j}-a_{k,j+1})/a_{k,j}^2 .
\]
Monotonicity and interval subadditivity give \(a_{k,j}\le a_{k,j+1}\le2a_{k,j}\). Direct subtraction gives
\(s_{k,j}/2\le I_{k,j+1}-I_{k,j}\le s_{k,j}\).
In particular \(1+\sum_{j<m}s_{k,j}\) lies between \(I_{k,m}\) and \(2I_{k,m}\). This uses the true extremal functions and holds for all \(k\ge2\). [Finite difference](DensityScaleSpikes.lean) · [Cumulative bounds](CumulativeDeficits.lean)

**Thresholded criterion for the historical problem.** Fix any nonnegative integer \(b\), and define
\[
 L_{k,b}(m)=1+\sum_{\substack{0\le j<m\\s_{k,j}>m^b}} s_{k,j}.
\]
Then \(r_3(N)=o(r_4(N))\) if and only if \(L_{4,b}(m)=o(L_{3,b}(m))\). In the formal implication the input for each \(k=3,4\) is that \((\lfloor\log_2 N\rfloor)^c r_k(N)\le N\) eventually for each fixed natural \(c\). This follows from the published quantitative density theorem. At most \(m^{b+1}\) is discarded. Since \(I_{k,m}\ge m^{b+2}\) eventually, \(I_{k,m}/2\le L_{k,b}(m)\le2 I_{k,m}\) eventually. Bounded doubling then transfers the comparison back from dyadic lengths to every integer length. In particular \(s_{k,j}\) exceeds any prescribed constant arbitrarily far out. The threshold restricts which terms contribute. It does not assert that the set of surviving indices has zero density. [Complete comparison](RareScaleComparison.lean) · [External-input interface](ManuscriptTransfer.lean) · [Published external source](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean)

This suggests comparing the total **negative departures from exact density-preserving doubling**, normalized at each individual progression length. Both inverse densities grow faster than every fixed power of the exponent; measuring their growth separately does not order their cumulative shortfalls. A comparison between the two sums remains to be proved. The finite-difference identity is elementary. No priority claim is made for this reformulation.

**Persistence of the cubic obstruction.** Write \(G(N)=r_4(N)^3/(Nr_3(N)^2)\). For every \(a,h\),
\[
 |\log G(2^{a+h})-\log G(2^a)|\le 3(\log2+4\sqrt{h\log2}).
\]
In the growing major-arc window of resolution \(H\), every test length \(X_{a+t}\) has \(\log G(X_{a+t})\ge\log G(2^a)-33H^4\), and all except at most \(144H^7\) indices in the \(H^8\)-term window satisfy the simultaneous tests on every exact maximizer. Thus a hypothetical arbitrarily large obstruction to the cubic inequality would persist on whole windows, including Fourier-uniform optimizers at increasingly fine resolution. [Score continuity](RatioPlateaux.lean) · [Joint statement](UniformCounterexamples.lean)

**Connection to the original R1 normalization.** For every \(p>X\), multiplying the norm of the R1 cyclic balanced Fourier coefficient at \(j\) by \(p\) gives exactly \(|F_A(2\pi(-j\bmod p)/p)|\). This includes its sign convention, actual interval density and \(1/p\) Fourier normalization. The major-arc bounds therefore apply to the original coefficient. Their scale still exceeds the needed density-dependent threshold in the sparse regime. [Exact coefficient transfer](CyclicMajorArcTransfer.lean) · [Little-o equivalence](HistoricalLittleO.lean) · [All rational centers](RationalArcCriterion.lean)
