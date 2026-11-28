"""Check witnesses and assemble the extremizer census. Standard library only."""
import argparse
import csv
from collections import defaultdict
from fractions import Fraction
from pathlib import Path


def table(path):
    return {int(n): int(k) for line in path.read_text().splitlines() if line.strip()
            for n, k in [line.split()]}


def integers(encoded):
    return tuple(map(int, encoded.split(",")))


def all_legal_subsets(n, length):
    """Independent bit-parallel exhaustive test over all 2^n subsets."""
    for mask in range(1 << n):
        for d in range(1, (n-1)//(length-1)+1):
            intersect = mask
            for i in range(1, length):
                intersect &= mask >> (i*d)
            if intersect:
                break
        else:
            yield mask


def largest_inside(vertices):
    """Exhaust all subsets by the number of chosen points, largest first."""
    from itertools import combinations
    for size in range(len(vertices), 0, -1):
        for subset in combinations(vertices, size):
            selected = set(subset)
            if all(2*b-a not in selected for a, b in combinations(subset, 2)):
                return size
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("sets", "extractions", "r3", "r4"):
        parser.add_argument(name, type=Path)
    parser.add_argument("walks", type=Path, nargs="+")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    r3, r4 = table(args.r3), table(args.r4)
    groups = defaultdict(dict)
    for line in args.sets.read_text().splitlines():
        n, t, encoded = line.split("\t")
        n, t = int(n), int(t)
        vertices = integers(encoded)
        selected = set(vertices)
        assert vertices == tuple(sorted(selected))
        assert 1 <= vertices[0] and vertices[-1] <= n and len(vertices) == r4[n]
        assert encoded not in groups[n]
        triples = [(a, b) for a in vertices for b in vertices if a < b and 2*b-a in selected]
        assert len(triples) == t and all(3*b-2*a not in selected for a, b in triples)
        groups[n][encoded] = [t]
    for n in range(1, min(20, max(groups))+1):
        masks = sorted(all_legal_subsets(n, 4), key=int.bit_count, reverse=True)
        assert r4[n] == masks[0].bit_count()
        found = {sum(1 << (v-1) for v in integers(s)) for s in groups[n]}
        assert found == {m for m in masks if m.bit_count() == r4[n]}
        assert r3[n] == max(map(int.bit_count, all_legal_subsets(n, 3)))
    for line in args.extractions.read_text().splitlines():
        ns, t, alpha, encoded, witness, nodes = line.split("\t")
        n, alpha = int(ns), int(alpha)
        row = groups[n][encoded]
        assert row == [int(t)] and int(nodes) > 0
        vertices, chosen = set(integers(encoded)), set(integers(witness))
        assert len(chosen) == alpha and chosen <= vertices
        assert all(2*b-a not in chosen for a in chosen for b in chosen if a < b)
        if n <= 24:
            assert largest_inside(sorted(vertices)) == alpha
        row.append(alpha)
    for path in args.walks:
        for line in path.read_text().splitlines():
            ns, t, mean, peak, encoded = line.split("\t")
            row = groups[int(ns)][encoded]
            mean, peak = Fraction(mean), Fraction(peak)
            assert len(row) == 2 and row[0] == int(t) and 0 <= mean <= peak
            row.extend([mean, peak])
    with args.out.open("w") as output:
        write = csv.writer(output, delimiter="\t", lineterminator="\n").writerow
        write(("N", "r4", "r3", "maximizers", "T_min", "T_max", "alpha3_min",
               "alpha3_max", "contains_r3_count", "J_min", "J_max", "peak_min", "peak_max"))
        for n, records in sorted(groups.items()):
            assert all(len(row) == 4 for row in records.values())
            triples, alpha, mean, peak = zip(*records.values())
            assert max(alpha) <= r3[n]
            write((n, r4[n], r3[n], len(records), min(triples), max(triples),
                   min(alpha), max(alpha), sum(a == r3[n] for a in alpha),
                   min(mean), max(mean), min(peak), max(peak)))


if __name__ == "__main__":
    main()
