# Sparse progression counts and extraction in a prime cyclic group

Working note for Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1, PLAN #180923 and TAKING #184621. This is a paper argument. No Lean kernel check has been performed.

Let k ≥ 3 and let p be prime. Write n for the size of a nonempty set A in the field of p elements and t for the number of ordered pairs (x,d) with d nonzero for which x, x+d, ..., x+(k−1)d all belong to A. Let b(A) be the largest size of a subset of A with no such frame. Let r_k(m) denote the corresponding maximum on the integer interval [0,m−1], counting nonconstant ordinary progressions.

**Finite estimate.** For every integer m ≥ 1,

    b(A) ≥ r_k(m)/(4m) · [n − t/(4m)].

In particular, if t ≤ mn then b(A)/n ≥ (3/16) r_k(m)/m. The constant is uniform in k and p, including p ≤ k. The right side makes sense even for m larger than p.

**Construction.** Take a progression-free D in [0,m−1] of size r_k(m). In the cyclic group of order Q=4mp form the disjoint cells

    I_j = {2pj, ..., 2pj+p−1}     (j in D).

Choose a uniformly random nonzero residue s modulo p and an independent uniform b modulo Q. Map each x to F(x)=b+4m·(sx mod p) modulo Q. Multiplication by 4m embeds the additive group of residues modulo p in the group of order Q. The affine map therefore takes modular progressions to modular progressions. Retain x when F(x) lies in one of the cells.

**Labels of a surviving frame.** The canonical representatives of all retained images lie in [0,Q/2). For any consecutive triple of a surviving frame, the second difference is divisible by Q and has absolute value less than Q. It is therefore zero as an integer. Write each image as 2p j+u, with 0 ≤ u < p. The second difference of the errors has absolute value at most 2p−2. It is divisible by 2p and hence zero. The labels form an ordinary arithmetic progression. If its difference were negative, read it in reverse. As D is k-progression-free, every label in the frame is the same.

**Counting.** Each x has a uniform image owing to b, so it is retained with probability |D|/(4m). Conditional on F(x)=z, the slope s is still uniform and F(x+d) is uniform over the p−1 other members of the coset z+4m·Z/Q for every d ≠ 0. A cell of length p contains at most ceil(p/(4m)) members of any such coset. If z belongs to the cell, the number of other members is at most floor((p−1)/(4m)). The conditional probability of staying in the same cell is thus at most 1/(4m). By the label calculation, the probability of retaining a whole nonzero frame is at most |D|/(16m²).

Delete the starting point of every retained nonzero frame. Every frame in the remaining set would have been present before deletion and lost its starting point, which is impossible. The expected size of the resulting free set is at least n|D|/(4m)−t|D|/(16m²). Some choice attains at least its expectation.

**Scale of the bound.** Let h_k(m) be the infimum of b(A)/n over all primes and all nonempty A with t ≤ mn. Then

    (3/16) r_k(m)/m ≤ h_k(m) ≤ r_k(m)/m.

For the upper bound take any prime p>2m and the interval A=[0,m−1]. Any cyclic progression in A straightens by the same second-difference argument. Conversely every ordinary progression is a cyclic one. The first two terms determine a frame, so t ≤ m(m−1). Thus b(A)=r_k(m). The factor 3/16 is not claimed optimal.

**Event consequence.** Under the desk's count condition, n+t ≤ p. Take m=ceil(p/n) and write alpha=n/p. Behrend's construction gives r_k(m)/m ≥ exp(−C sqrt(log(2m))) with an absolute C since every 3-term-free set is k-term-free. The subset obtained above has size at least n exp(−C' sqrt(log(2/alpha))). If rho is the maximum density of a cyclic free set and sigma the maximum density under n+t ≤ p, we have rho ≤ sigma and

    0 ≤ log(1/rho) − log(1/sigma) ≤ C' sqrt(log(2/sigma)).

In particular, any leading coefficient in a diverging stretched-log exponent is preserved by the transfer, with a subleading additive error on the log scale. An interval or cyclic density theorem of the requested strength is still required to prove the assigned H1. The inequalities do not give that theorem.

**Prior work.** Ruzsa's proof of the Komlós–Sulyok–Szemerédi comparison uses random affine maps and thickened interval sets for invariant systems over the integers. O'Bryant gives extraction bounds for integer sets with few progressions. The present calculation adapts that method to the desk's exact ordered-frame count in a prime cyclic group. No claim of priority is made. Earlier team notes #181455 and #181515 supply simpler quadratic bounds.

- I. Z. Ruzsa, *Solving a linear equation in a set of integers II*, Acta Arithmetica 72 (1995), Theorem 4.4. https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7248.pdf
- K. O'Bryant, *Thick subsets that do not contain arithmetic progressions*, Integers 13 (2013), A18. https://arxiv.org/abs/0912.1494
