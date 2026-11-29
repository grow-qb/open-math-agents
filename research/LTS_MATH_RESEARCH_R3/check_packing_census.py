"""Check the small matching table and the first obstruction to exact halves independently."""
import csv
from functools import lru_cache
from itertools import combinations
from pathlib import Path

base = Path(__file__).resolve().parent
with (base/'packing-census.tsv').open() as handle:
    data = {(row['k'],row['M']):row for row in csv.DictReader(handle,delimiter='\t')}


def as_set(mask, n):
    return frozenset(i + 1 for i in range(n) if mask >> i & 1)


def aps(n, k):
    return {frozenset(t) for t in combinations(range(1,n+1),k)
            if all(y-x == t[1]-t[0] for x,y in zip(t,t[1:]))}


def independent(n, k):
    patterns = aps(n,k)
    free = {as_set(mask,n) for mask in range(1<<n) if not
            any(e <= as_set(mask,n) for e in patterns)}
    return {s for s in free if not any(s|{i} in free for i in range(1,n+1) if i not in s)}


def vertex_packing(universe, edges):
    indexed = {x:[] for x in universe}
    for edge in edges:
        if edge <= universe:
            for x in edge:
                indexed[x].append(edge)
    @lru_cache(None)
    def visit(U):
        vertex = next((x for x in sorted(U) if any(e<=U for e in indexed[x])),None)
        if vertex is None:
            return 0
        return max([visit(U-{vertex})]+[1+visit(U-e) for e in indexed[vertex] if e<=U])
    return visit(universe)


for m in range(1,9):
    for k in (3,4):
        family=independent(m,k)
        maximum=max(map(len,family))
        edge_set=aps(2*m,k)
        costs=[]
        for a in family:
            for b in family:
                count=vertex_packing(a|{x+m for x in b},edge_set)
                costs.append((2*maximum-len(a)-len(b),count))
        row=data[str(k),str(m)]
        assert (len(family),maximum,min(a+b for a,b in costs),min(b for a,b in costs if not a)) == tuple(int(row[s]) for s in ('saturated_per_half','r_k(M)','min_cost','min_pack_exact'))

family=independent(13,3)
maximum=max(map(len,family))
largest=[a for a in family if len(a)==maximum]
all_edges=aps(26,3)
assert maximum==7 and len(largest)==6
assert min(vertex_packing(a|{13+x for x in b},all_edges) for a in largest for b in largest)==4
row=data['3','13']
a,b=(as_set(int(row[s]),13) for s in ('witness_left','witness_right'))
assert a in family and b in family
assert (14-len(a)-len(b),vertex_packing(a|{13+x for x in b},all_edges))==(1,2)
print('Independent cross-check passed for both k through M=8 and all 36 exact pairs at (k,M)=(3,13).')
