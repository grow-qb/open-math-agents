"""Verify pointwise Bellman certificates, three-free witnesses and summary ranges."""
import csv
import gzip
import sys
from collections import defaultdict
from fractions import Fraction


def audit(certificates, summary):
    groups = defaultdict(dict)
    with gzip.open(certificates, "rt") as stream:
        for line in stream:
            ns, encoded, witness, values = line.rstrip().split("\t")
            n = int(ns)
            vertices = tuple(map(int, encoded.split(",")))
            assert n > 0 and vertices == tuple(sorted(set(vertices)))
            assert 1 <= vertices[0] <= vertices[-1] <= n
            assert vertices not in groups[n]
            weights = tuple(map(Fraction, values.split(",")))
            assert len(weights) == len(vertices)
            potential = dict(zip(vertices, weights))
            triples = 0
            for y, value in potential.items():
                partners = [(x, 2*y-x) for x in vertices if x < y and 2*y-x in potential]
                assert value >= 0
                if partners:
                    assert 2*value == 2 + max(potential[x]+potential[z] for x, z in partners)
                else:
                    assert value == 0
                for x, z in partners:
                    assert z+(y-x) not in potential
                triples += len(partners)
            subset = set(map(int, witness.split(",")))
            assert subset <= potential.keys() and all(2*y-x not in subset
                        for x in subset for y in subset if x < y)
            groups[n][vertices] = (triples, len(subset), sum(weights)/len(weights), max(weights))
    with open(summary) as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    assert list(groups) == [int(row["N"]) for row in rows]
    for row in rows:
        n, r3, r4 = map(int, (row["N"], row["r3"], row["r4"]))
        records = groups[n]
        assert len(records) == int(row["maximizers"]) and all(len(v) == r4 for v in records)
        triples, alpha, mean, peak = zip(*records.values())
        for values, col in ((triples,"T"), (alpha,"alpha3"), (mean,"J"), (peak,"peak")):
            assert min(values) == Fraction(row[col+"_min"])
            assert max(values) == Fraction(row[col+"_max"])
        assert sum(v == r3 for v in alpha) == int(row["contains_r3_count"])
    print(sum(map(len, groups.values())), "pointwise certificates and extraction witnesses passed")


if __name__ == "__main__":
    audit(*sys.argv[1:])
