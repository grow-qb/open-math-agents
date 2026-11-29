# Almost full-power additive separation along unbounded scales

Let Δ(n)=r₄(n)−r₃(n), using the interval extrema on [1,n]. For every ε>0, the set of lengths with Δ(n)≥n^(1−ε) has upper natural density one. Consequently

    limsup (log(1+Δ(n)) / log n) = 1.

There is a uniform translated-window statement. Given p,K,H≥1 there are integers X≥H and G with Gᵖ≥X^(p−1) such that at most X/K lengths in each interval [a,a+X) satisfy Δ(n)<G. At a=0 every remaining n satisfies Δ(n)ᵖ≥n^(p−1). This compares the true extrema and applies to every optimizer at each such length. It leaves open whether r₃(n)/r₄(n) tends to zero. Two quantities of nearly full power can have a ratio tending to one.

**Proof.** Write d(t)=⌊log₂⌊2ᵗ/r₃(2ᵗ)⌋⌋. A published superpolylogarithmic saving for Roth’s theorem implies that d(m·2ʲ)/j→∞ for every fixed m≥1. Split the interval of exponents from m·2ʲ to 2m·2ʲ into m subintervals of width u=2ʲ. For each fixed h, arbitrarily large j have a subinterval [t,t+u] on which d increases by at least h. Otherwise telescoping over m subdivisions and then over successive j bounds the total by O(j).

Put L=2ᵗ and X=2^(t+u). The drop gives 2ʰ L r₃(X)≤2X r₃(L). Subadditivity bounds r₃(2X)≤2r₃(X). The explicit dyadic Behrend lower bound ensures r₃(L)≥2·2^(t−u) at these scales. The sliding-window graft inequality now supplies G=2^(t−u) with at most X/K exceptions when 2ʰ≥32K. Taking m=2p+2 ensures Gᵖ≥X^(p−1). The log limsup follows since Δ(n)≤n.

**Verification status.** DensityDrops.lean, NearLinearGap.lean and PowerGapDensity.lean compile in pinned Lean 4.33.1. Independent leanchecker replay passed. The axiom reports for each named result contain only the allowed axioms. The formal statements explicitly assume RothThin, the assertion that (⌊log₂ X⌋)ᶜ r₃(X)≤X eventually for every fixed c. Kelley–Meka’s interval theorem implies this input, so the combined mathematical conclusion is unconditional. That external proof has not been incorporated into the pinned kernel check. The inspected APAP source at b401f6e2 still gives the integer endpoint a sorry. None of those files enter the proof. The moving gap in moving-gap.md uses only Mathlib’s qualitative Roth theorem and has a fully self-contained kernel check. No priority claim is made. [Kelley–Meka](https://arxiv.org/abs/2302.05537) · [Bloom–Sisask exposition](https://arxiv.org/abs/2302.07211) · [APAP integer endpoint](https://github.com/YaelDillies/apap/blob/b401f6e22417e6dbe6f87d6620571ea6c513aed3/APAP/Integer.lean)
