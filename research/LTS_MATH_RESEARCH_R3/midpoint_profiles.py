"""Certify midpoint lifetimes of supplied four-free sets with exact arithmetic."""
import argparse
import gzip
from fractions import Fraction
from pathlib import Path
import sys

import numpy as np


def legal_moves(vertices):
    index = {v: i for i, v in enumerate(vertices)}
    return [[(j, index[2*y-x]) for j, x in enumerate(vertices[:i]) if 2*y-x in index]
            for i, y in enumerate(vertices)]


def policy_system(moves, policy):
    n = len(moves)
    matrix = np.eye(n, dtype=np.int64) * 2
    rhs = np.zeros(n, dtype=np.int64)
    for i, options in enumerate(moves):
        if options:
            left, right = options[policy[i]]
            matrix[i, left] -= 1
            matrix[i, right] -= 1
            rhs[i] = 2
    return matrix, rhs


def optimal_choices(moves, values):
    return [max(range(len(opts)), key=lambda j: values[opts[j][0]] + values[opts[j][1]])
            if opts else 0 for opts in moves]


def certified(moves, values):
    return all(v >= 0 and (2*v == 2 + max(values[j]+values[k] for j,k in opts)
                           if opts else v == 0) for v, opts in zip(values, moves))


def exact_linear_system(matrix, rhs):
    from sympy import Matrix, ZZ
    A = Matrix(matrix.tolist()).to_DM(domain=ZZ)
    b = Matrix(rhs.tolist()).to_DM(domain=ZZ)
    numerators, denominator = A.solve_den(b)
    return [Fraction(int(x), int(denominator)) for x in numerators.to_Matrix()]


def lifetimes(vertices):
    moves = legal_moves(vertices)
    policy = [0]*len(moves)
    for _ in range(100):
        matrix, rhs = policy_system(moves, policy)
        values = np.linalg.solve(matrix, rhs)
        best = optimal_choices(moves, values)
        change = False
        for i, opts in enumerate(moves):
            if opts:
                left, right = opts[best[i]]
                if 2+values[left]+values[right] > 2*values[i]+1e-8:
                    policy[i] = best[i]
                    change = True
        if not change:
            break
    # Approximation can suggest a certificate. Only exact equalities accept it.
    for cap in (10000, 1000000):
        exact = [Fraction(float(v)).limit_denominator(cap) for v in values]
        if certified(moves, exact):
            return exact
    while True:
        matrix, rhs = policy_system(moves, policy)
        exact = exact_linear_system(matrix, rhs)
        if certified(moves, exact):
            return exact
        best = optimal_choices(moves, exact)
        for i, opts in enumerate(moves):
            if opts:
                left, right = opts[best[i]]
                if 2*exact[i] < 2+exact[left]+exact[right]:
                    policy[i] = best[i]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sets", type=Path, help="TSV with interval, triple count, sorted vertices")
    parser.add_argument("--first", type=int, default=1)
    parser.add_argument("--last", type=int, required=True)
    parser.add_argument("--certificates", type=Path, help="optional gzip TSV of all vertex values")
    args = parser.parse_args()
    certificates = gzip.open(args.certificates, "wt") if args.certificates else None
    cache = {}
    checked = 0
    for line in args.sets.read_text().splitlines():
        n, triples, encoded = line.split("\t")
        n = int(n)
        if not args.first <= n <= args.last:
            continue
        vertices = tuple(map(int, encoded.split(',')))
        reflected = tuple(n+1-x for x in reversed(vertices))
        key = min(vertices, reflected)
        # The moves are preserved by reflecting the entire interval.
        if key not in cache:
            values = lifetimes(key)
            cache[key] = values
        values = cache[key] if key == vertices else cache[key][::-1]
        mean, peak = sum(values, Fraction())/len(values), max(values)
        if certificates:
            print(n, encoded, ",".join(map(str, values)), sep="\t", file=certificates)
        print(n, triples, mean, peak, encoded, sep="\t")
        checked += 1
    if certificates:
        certificates.close()
    print(f"{checked} exact mean and peak records including reflections", file=sys.stderr)


if __name__ == "__main__":
    main()
