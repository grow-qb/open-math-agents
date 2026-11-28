"""Finite cross-checks of the two digit constructions using ordinary Python integers."""

from collections import defaultdict
from random import Random


def progressions(modulus, digits):
    for x in digits:
        for y in digits:
            if x == y:
                continue
            z = (2*y-x) % modulus
            w = (3*y-2*x) % modulus
            if z in digits and w in digits:
                yield x, y, z, w


def two_arc_lifts(p):
    return {z % p: z for z in range(-p, p)
            if (3*abs(z) < p if z % 2 == 0 else 9*abs(z) < 2*p)}


def two_arc_check():
    comparisons = 0
    for p in range(9, 550, 18):
        digits = two_arc_lifts(p)
        assert len(digits)*9 == 5*p
        weight = {z: z*z + (z % 2)*p*p for z in digits.values()}
        for residues in progressions(p, digits):
            x, y, z, w = map(digits.__getitem__, residues)
            assert weight[x]+weight[w]-weight[y]-weight[z] >= (y-x)**2
            comparisons += 1
    return comparisons


def exceptional_check():
    comparisons = 0
    for p in range(13, 414, 4):
        q = (p-1)//4
        digits = set(range(2*q+1)) | {2*q+2}
        exceptional = (3, 2*q+2, 0, 2*q-1)
        folded = []
        weight = {z: z*z + (z % 2)*p*p for z in digits}
        for x, y, z, w in progressions(p, digits):
            assert weight[x]+weight[w]-weight[y]-weight[z] >= (y-x)**2
            if x+z != 2*y or y+w != 2*z:
                folded.append((x,y,z,w))
            comparisons += 1
        assert set(folded) == {exceptional, exceptional[::-1]}
    return comparisons


def shift_check(radix, dimension, positions, shifts):
    p = radix**dimension
    assert positions <= p
    lifts = two_arc_lifts(p)
    powers = [radix**i for i in range(dimension)]
    energy = {z: z*z+(z % 2)*p*p for z in lifts.values()}
    largest = 0
    examined = 0
    for shift in shifts:
        bands = defaultdict(set)
        for x in range(1, positions+1):
            coords = [(b*x+t) % p for b,t in zip(powers, shift)]
            if all(a in lifts for a in coords):
                score = sum(energy[lifts[a]] for a in coords)
                bands[(4*score)//(p//radix)**2].add(x)
        for members in bands.values():
            for x in members:
                for y in members:
                    if x < y:
                        assert not (2*y-x in members and 3*y-2*x in members)
            examined += 1
            largest = max(largest,len(members))
    return examined, largest


if __name__ == "__main__":
    print("two-arc modular four-term progressions checked:", two_arc_check())
    print("EKL modular four-term progressions checked:", exceptional_check())
    exhaustive = [(a,b) for a in range(81) for b in range(81)]
    print("B=9, dimension 2, all 6561 shifts, nonempty fibers and largest:",
          shift_check(9, 2, 81, exhaustive))
    rng = Random(142)
    sample = [[rng.randrange(729) for _ in range(3)] for _ in range(80)]
    print("B=9, dimension 3, 80 sampled shifts, nonempty fibers and largest:",
          shift_check(9, 3, 729, sample))
