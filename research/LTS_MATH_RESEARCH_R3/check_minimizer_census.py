"""Check the dynamic program against direct submask search through 12 positions."""
import csv
from fractions import Fraction
from pathlib import Path
import sys

def triples(mask, length, width):
    return sum(all(mask >> (start + step * i) & 1 for i in range(length))
               for step in range(1, width) for start in range(width - (length-1)*step))

def scan(width):
    table = {}
    score = [Fraction(0)]*4
    counters = [0, 0, 0]
    for mask in range(1, 1<<width):
        if triples(mask, 4, width):
            continue
        counters[0] += 1
        size = mask.bit_count()
        span = mask.bit_length() - (mask & -mask).bit_length() + 1
        count = triples(mask, 3, width)
        table[mask] = (Fraction(size + count, size**3), size, count)
        sub = mask
        candidates = []
        while sub:
            candidates.append(table[sub])
            sub = (sub-1)&mask
        optimum = min(c[0] for c in candidates)
        best = [c for c in candidates if c[0]==optimum]
        low, high = min(c[1] for c in best), max(c[1] for c in best)
        beta = max(c[1] for c in candidates if not c[2])
        counters[1] += low < size
        counters[2] += low != high
        vals = (Fraction(size**3, span*low**2), Fraction(size**3, span*beta**2),
                max(Fraction(t,s) for _,s,t in best), Fraction(size,low))
        score = list(map(max,score,vals))
    return counters + score

with Path(sys.argv[1]).open() as source:
    rows = list(csv.reader(source, delimiter='\t'))[1:]
for n in range(1,13):
    row = rows[n-1]
    expected = [int(v) for v in row[1:4]] + [Fraction(row[i]) for i in (4,6,8,10)]
    assert scan(n)==expected, n
print('Direct enumeration verified all counts and four optima through N=12.')
