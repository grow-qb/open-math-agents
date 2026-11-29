"""Exact additive energy and the proposed energy/independence ratio on optimizers."""
import argparse
import csv
import gzip
from collections import Counter, defaultdict
from fractions import Fraction


def profiles(path):
    groups = defaultdict(list)
    with gzip.open(path, "rt") as source:
        for line in source:
            ns, points, witness, _ = line.rstrip().split("\t")
            a = tuple(map(int, points.split(",")))
            beta = len(witness.split(","))
            sums = Counter(x+y for x in a for y in a)
            differences = Counter(x-y for x in a for y in a)
            energy = sum(n*n for n in sums.values())
            assert energy == sum(n*n for n in differences.values())
            ratio = Fraction(energy, len(a)*beta**2)
            groups[int(ns)].append((ratio, energy, beta, a))
    return groups


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates")
    parser.add_argument("output")
    args = parser.parse_args()
    data = profiles(args.certificates)
    with open(args.output,"w") as f:
        writer = csv.writer(f,delimiter="\t",lineterminator="\n")
        writer.writerow(("N","optimizers","minimum_E","maximum_E","minimum_ratio","maximum_ratio","maximizing_set"))
        for n, rows in sorted(data.items()):
            hi = max(rows)
            writer.writerow((n,len(rows),min(x[1] for x in rows),max(x[1] for x in rows),
                             min(rows)[0],hi[0],",".join(map(str,hi[3]))))
    n, row = max(((n,max(xs)) for n,xs in data.items()),key=lambda pair:pair[1][0])
    print("global maximum",n,row)
    for n in [41,54,63,74]:
        print(n,min(data[n])[:3],max(data[n])[:3])
