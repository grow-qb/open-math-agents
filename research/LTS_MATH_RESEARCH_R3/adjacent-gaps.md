# Simultaneous near-linear separation and the published density theorem

For each fixed integer j≥3 and ε>0, the set of n on which both

    rⱼ(n)−rⱼ₋₁(n) ≥ n^(1−ε)
    rⱼ₊₁(n)−rⱼ(n) ≥ n^(1−ε)

has upper natural density one. In particular the gaps from three to four and four to five have almost full power simultaneously, for the true integer-interval maxima at the same lengths. The integer kernel statement joint_upper_density lets every p,K,H be prescribed, then gives an X≥H with at most X/K exceptions to either power inequality gᵖ≥nᵖ⁻¹ in [0,X). The stronger shared_windows is uniform over all origins a, with the threshold measured on the selected window scale X. This is an additive separation. It does not settle the relative size of r₃ and r₄.

## Common scale

For k=j−1 and k=j use the same central function rⱼ. The separated prefix gives gain rₖ₊₁(L)≥rⱼ(L). Subadditivity controls the summed cost of the displaced suffix on any window by 2L rₖ(X+2L)≤2L rⱼ(X+2L). A single drop in the normalized central density therefore controls both exceptional sets. The elementary lower bound for r₃ at the short scale is valid for rⱼ by monotonicity in progression length. Telescoping central density bits on dyadic log intervals and applying the published superlogarithmic density upper bound gives the displayed consequence. In contrast, merely intersecting two sets of upper density one would not justify simultaneous separation.

## Source-level verification

The nine Lean modules from ExtremalSubadd through PublishedComparisons prove the finite estimates, the simultaneous conclusion from a single explicitly typed density hypothesis and the full official **lower** statement from the external density theorem. The endpoint k=2 is proved separately. Here lower is the catalog's name for the upper estimate rₖ(N)=o(N/log N).

The September manuscript supplies the theorem OAI.Erdos3.manuscriptQuantitativeDensityTheorem in Results/Conclusions.lean. Its model states rₖ(N) ≤ C N exp(−c(log log N)^(1+η)). Its own QuantitativeDensityBound.eventually_logarithmic already establishes decay against arbitrarily many powers of log. Our transfer proves equality of its finite-powerset maximum and the official supremum, gives the integer dyadic-log estimates and retains all the quantifiers. The transfer reproduces the published analytic implication independently on the campaign pin and makes no priority claim for it.

[OpenAI manuscript and Lean sources](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions) · [Source theorem](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean) · [Source model](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Model.lean)

At commit adc7f124 the transitive local import closure of Results/Conclusions numbered 4,136 files and 52,171,954 bytes. The checkout's recorded Git blob digests were checked while fetching them. All 403 distinct Mathlib module paths referenced were present in the external pinned Mathlib tree d13f23b7. The external Lean 4.34.1 project was not rebuilt in the isolated 4.33.1 environment. To test definitional identity we retained Model.lean byte-for-byte after its umbrella import, substituted the campaign's import, and compiled the resulting four wrapper theorems. Both rfl model checks and the two fully quantified implications passed leanchecker and transitive axiom inspection. The generator check_density_interface.py verifies the exact upstream source digest before writing this module. It requires the original Model.lean as first argument and an output path as second. No external theorem was added as an axiom. The local formal implication and external supporting result have separate verification histories.

The desk had already recorded Halldon's route from the reciprocal formulation and team note #173584 on the external work. This branch contributes the direct formal interface and the simultaneous comparison. No duplicate upstream proof was submitted.
