"""Construct a divisor cover with padded small prime powers and two prime blocks.

Every d has an explicitly assigned multiple. The verification uses integer
arithmetic, including the size cap; parameters are selected for a D^3 cap.
"""
from array import array
from math import gcd, isqrt, lcm, log
import sys


def least_prime_factors(D):
    least = array('I', range(D+1))
    for p in range(2,isqrt(D)+1):
        if least[p] == p:
            for n in range(p*p, D+1, p):
                if least[n] == n:
                    least[n] = p
    return least


def blocks_for_primes(D, Y, least):
    """In each dyadic band give each prime a block, with product/prime <= sqrt(D)."""
    mapping = {}
    blocks = []
    product = 1
    band = -1
    for p in range(Y+1,D+1):
        if least[p] != p:
            continue
        new_band = p.bit_length()
        if new_band != band or product > isqrt(D):
            if product != 1:
                blocks.append(product)
            product = 1
            band = new_band
        mapping[p] = len(blocks)
        product *= p
    if product != 1:
        blocks.append(product)
    return mapping, blocks


def construct(D):
    least = least_prime_factors(D)
    # Select the largest cutoff Y such that the padding L divides no
    # size allowance larger than D. A cutoff of order log D is possible.
    base = 1
    Y = 1
    while Y < D:
        updated = lcm(base,Y+1)
        if updated**2 > D:
            break
        base = updated
        Y += 1
    L = base**2
    mapping, blocks = blocks_for_primes(D,Y,least)
    cover = set()
    for d in range(1,D+1):
        q = d//gcd(L,d)
        if q*Y <= D or q==1 or least[q]==q:
            v = L*q
        else:
            s = least[q]
            t = least[q//s]
            assert Y < s <= t
            v = L*(q//(s*t))*blocks[mapping[s]]*blocks[mapping[t]]
        assert v % d == 0
        # Within one dyadic band the largest prime is less than twice any member.
        assert v <= 4*D**3
        cover.add(v)
    return Y,len(cover),max(cover)


if __name__=='__main__':
    for D in map(int,sys.argv[1:]):
        Y,size,biggest = construct(D)
        print(D,Y,size,biggest,round(size/(D/log(D)),3),flush=True)
