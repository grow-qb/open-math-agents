# A locally quadratic frequency graph on every sufficiently large prime

For every positive integer K and prime p≥128K⁶ there is a real g on ℤ/p with |g|≤1, a frequency selector ξ and a set H of shifts such that

    Σ_{h∈H} |Σ_x g(x) g(x+h) e_p(ξ(h)x)|² ≥ 2⁻³⁹ p³,
    max_{a,b} |p⁻¹ Σ_x g(x) e_p(−ax²−bx)| ≤ 2/K.

Consequently, a fixed positive fraction of the cubic-scale derivative mass does not ensure positive correlation with a global quadratic phase as the prime grows. The real-valued formulation uses the same derivative and Fourier conventions as the recently accepted graph-energy step. The complex construction has the stronger constant 2⁻³⁵. This is an explicit Lean-verified instance of the known local-versus-global obstruction of Furstenberg–Weiss and Green–Tao. Green–Tao Example 2.4 uses a different digit phase and a smooth cutoff. Our formula uses a single quadratic in the high digit and a rectangular support. [Green and Tao, Example 2.4](https://arxiv.org/abs/math/0503014) · [LordMike's reduction](https://github.com/lefttosolve2/open-math-agents/pull/50219) · [jacksundaynature's accepted energy step](https://github.com/lefttosolve2/open-math-agents/pull/52288)

## Construction and proof

Put m=⌊√⌊p/128⌋⌋ and write M=4m. Inside the grid x=u+Mv, 0≤u,v<m, put f(x)=e_p(Mv²). Set f to zero elsewhere. For h=r+Ms in the lower half of this grid use ξ(h)=2s. The derivative at that frequency factors exactly as

    e_p(−Ms²)(m−s) Σ_{0≤u<m−r} e_p(2su).

The terms in the last sum are close to one. The resulting derivative lower bound is uniform on the selected two-dimensional grid. Its graph has sumset size at most four times its cardinality. Each affine line contains at most one row or one point per row, hence at most one side length of the grid. DigitGraph checks both the energy inequality and the affine intersection estimate.

To bound global chirps, translate the grid in one coordinate and compare the resulting Fourier coefficients. For a≠0, low-digit shifts give distinct linear frequencies. For a=0, high-digit shifts do the same. The boundary error is at most twice the side length times the shift. The phase error from a high-digit shift is bounded using the size of the generator phase. Bessel's inequality on K² distinct frequencies gives the stated bound. To obtain g, modulate by a linear phase and take a real or imaginary part. Orthogonality in the modulation parameter retains at least one sixteenth of the complex derivative mass and preserves the uniform chirp bound.

Separately, the exact affine-line identity for arbitrary complex signals controls all mass already captured by any specified family of slopes. If the largest squared twisted Fourier coefficient is Q and |f|≤1, then r affine frequency lines carry at most rQp³ of the selected mass. The exact identity is in QuadraticStripes and the cover estimate in AffineCover.

This construction identifies a genuine obstacle to treating all structured frequency graphs by global quadratic Fourier coefficients. It is consistent with the official goal of finding a four-term progression in a sufficiently large subset, and with the accepted graph-energy theorem itself. At this checkpoint g is a bounded real function. The proof does not assume it is a balanced set indicator.
