"""Exhaustive small-prime tests of the affine extraction inequalities."""
from fractions import Fraction
from itertools import combinations


def frames(p, k, cyclic):
    result = []
    for a in range(p):
        for d in range(1, p):
            if not cyclic and a + (k - 1) * d >= p:
                break
            result.append(sum(1 << i for i in {(a+j*d) % p for j in range(k)}))
    return result


def subset_table(n, forbidden):
    """Largest independent subset of each mask, using one contained edge."""
    result = bytearray(1 << n)
    for mask in range(1, len(result)):
        edge = next((s for s in forbidden if mask & s == s), 0)
        if edge == 0:
            result[mask] = mask.bit_count()
        else:
            bits = edge
            while bits:
                bit = bits & -bits
                result[mask] = max(result[mask], result[mask ^ bit])
                bits -= bit
    return result


def check(p, k):
    ordered = frames(p, k, True)
    extremal = subset_table(p, set(ordered))
    interval_ext = subset_table(p, set(frames(p, k, False)))
    sparse = 0
    for A in range(1, 1 << p):
        n = A.bit_count()
        t = sum((A & e) == e for e in ordered)
        if n+t > p:
            continue
        sparse += 1
        m = (p+n-1)//n
        r = interval_ext[(1<<m)-1]
        assert 32*m*extremal[A] >= 3*n*r
        for L in range(1,p//4+1):
            M = p//(4*L)
            h = sum(L-(k-1)*d for d in range(1,(L-1)//(k-1)+1))
            r = interval_ext[(1<<M)-1]
            assert extremal[A]*p*(p-1) >= r*(n*L*(p-1)-t*h)
    return sparse


if __name__ == '__main__':
    for p in [2,3,5,7,11,13,17]:
        for k in [3,4,5]:
            print(p,k,check(p,k),flush=True)
