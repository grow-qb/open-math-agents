"""Classify all interval sets that are three-free and inclusion-maximal four-free."""
import json
from functools import cache


def enumerate_fixed_points(length):
    options = []
    for x in range(length):
        rows = [1 << x]
        for d in range(-x, x + 1):
            triple = (x - d, x + d, x + 2*d)
            if d and min(triple) >= 0 and max(triple) < length:
                rows.append(sum(1 << v for v in triple))
        options.append(rows)

    @cache
    def three_free(mask):
        return not any(mask & (mask >> d) & (mask >> (2*d))
                       for d in range(1, (length + 1)//2))

    found = set()
    @cache
    def search(mask):
        shortest = None
        for rows in options:
            if any(mask & row == row for row in rows):
                continue
            candidates = {mask | row for row in rows if three_free(mask | row)}
            if not candidates:
                return
            if shortest is None or len(candidates) < len(shortest):
                shortest = candidates
        if shortest is None:
            found.add(mask)
            return
        for enlarged in shortest:
            search(enlarged)
    search(0)
    return [[x+1 for x in range(length) if (m >> x) & 1] for m in sorted(found)]


if __name__ == "__main__":
    for n in range(1, 54):
        print(json.dumps({"N": n, "sets": enumerate_fixed_points(n)}, separators=(",", ":")))
