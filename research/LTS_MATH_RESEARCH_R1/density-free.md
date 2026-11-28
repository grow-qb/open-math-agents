# The density hypothesis can be removed

Let D≥2, Q=lcm(1,…,D), L=QD⁹, and N≥10¹³L. For **every** A⊆[1,N], set α=|A|/N. Then either there are at least α³N²/(10¹²L) ordered nonconstant integer three-term progressions of step divisible by Q and absolute value at most N/(10⁹D⁹), or **every** prime 2N<p<4N has a Fourier coefficient of 1_A−α1_[1,N] of modulus at least α²/(10¹⁴L) outside the closed denominator-D arcs. The quantifier on A includes the empty set; there the count bound equals zero. In contrast to the first proof, this statement allows α²N to be arbitrarily small. Lean declaration: Erdos142Ambient.density_free_alternative.

The exact endpoint is now proved in sharp-length.md. The argument on this page recorded the earlier sufficient threshold. For the counting alternative that earlier bound gives the right geometric scale QD⁹ in the length hypothesis up to an absolute constant: on the full interval both positive conclusions fail if N<10⁹L. The density-free theorem and the obstruction originally left a factor of 10⁴ between sufficient and necessary length constants. This comparison holds for the precise step cutoff just stated.

## Why the sparse range works

Use the earlier argument if α²N≥10¹³L. In the complementary range take a prime with no minor coefficient reaching s=α²/(10¹⁴L). Let h be the minor-frequency part of the balanced indicator, M=1_A−h the model, and δ=|A|/p. Parseval gives Σₓh(x)²≤p²s². Since ps≤1 and ps≤|A|/1000, this is at most |A|/1000. The second bound uses p≤4N, α≤1 and αN=|A|.

For every d=Qe with 0≤e<floor(N/(10⁹L)) and t=d or 2d, the major component of M changes by at most α/10⁶ under translation by t. The interval baseline changes only at the exceptional centers in WindowEdges. The square of the resulting total model variation, summed over centers, is at most |A|/1000. Writing 1_A=M+h gives
```
Σₓ (1_A(x)−1_A(x+t))² ≤ 9|A|/1000.
```
If x belongs to A but fails to start a d-triple, at least one of the two translates is missing. Thus at least 9|A|/10 points start a triple for **each** such d. Representatives do not wrap into the interval because 2N<p. Summing the positive interior steps and including their reversals gives the stronger sparse-range count αN²/(10¹⁰L). The argument handles integer rounding explicitly. The declaration rich_if_no_witness gives the all-steps estimate whenever p²s²≤|A|/1000, independently of the chosen form of s.

## Extremizers and arbitrary sparse sets

For a nonempty three-free A, the count branch is impossible, so the spectral witness exists. In particular this conclusion holds simultaneously as a theorem for all integer 2≤D≤log(N)/100 when log N≥256, for every such A. The proof of this extension needs only the elementary lcm bound, and works even for sets much smaller than the Roth maximum. For a nonempty four-free set, at most |A|/3 triples can have any one positive step. Consequently the same argument yields a minor-arc coefficient of size at least √|A|/(40p) at each eligible prime. These certificates describe the Fourier spectrum of the input; determining the size of an extremizer remains open.

The proof uses standard Parseval and translation estimates. No priority claim is made for the analytic techniques or for the exact finite statement. The comparison literature is in related-work.md. The proof of the predecessor with its density assumption, and the check for the original constants, remain in AmbientAlternative.lean.
