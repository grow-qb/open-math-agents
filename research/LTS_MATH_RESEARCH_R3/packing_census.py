"""Exact matching costs on pairs of inclusion-maximal progression-free intervals."""
import argparse
from functools import lru_cache
from itertools import product
import sys


def edges(length, k):
    return [sum(1 << (x + j*d) for j in range(k))
            for d in range(1, length) for x in range(length-(k-1)*d)]


def census(m, k):
    short = edges(m, k)
    cross = [e for e in edges(2*m, k) if e >> m and e & ((1 << m)-1)]
    valid = {x for x in range(1 << m) if all(x & e != e for e in short)}
    saturated = sorted(x for x in valid if all(x | (1 << i) not in valid
                                               for i in range(m) if not (x >> i & 1)))
    top = max(x.bit_count() for x in valid)

    @lru_cache(maxsize=100000)
    def matching(family):
        if not family:
            return 0
        e, *rest = family
        skip = matching(tuple(rest))
        use = 1 + matching(tuple(f for f in rest if not (f & e)))
        return max(skip, use)

    best, exact_only = 2*m + 1, 2*m + 1
    winner = ()
    for a, b in product(saturated, repeat=2):
        penalty = 2*top-a.bit_count()-b.bit_count()
        if penalty > best and penalty:
            continue
        united = a | (b << m)
        pack = matching(tuple(e for e in cross if united & e == e))
        cost = penalty + pack
        if not penalty:
            exact_only = min(exact_only, pack)
        if cost < best:
            best, winner = cost, (a, b, penalty, pack)
    return (k, m, top, len(saturated), best, exact_only, *winner)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-half', type=int, default=14)
    args = parser.parse_args()
    print('k M r_k(M) saturated_per_half min_cost min_pack_exact witness_left witness_right penalty packing'.replace(' ', '\t'), flush=True)
    for m in range(1, args.max_half+1):
        for k in (3,4):
            print(*census(m, k), sep='\t', flush=True)
