"""Exact difference checks and floating-point Fourier diagnostics for Singer sets."""
from math import isqrt
import numpy as np


def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def projective_orbit(q):
    """Orbit of multiplication by X modulo X³-aX-b on projective points."""
    v = q*q + q + 1
    for a in range(1, q):
        for b in range(1, q):
            if any((x**3 - a*x - b) % q == 0 for x in range(q)):
                continue
            x, y, z = 1, 0, 0
            hits = []
            for i in range(v):
                if z == 0:
                    hits.append(i + 1)
                x, y, z = b*z % q, (x + a*z) % q, y
                if y == z == 0:
                    break
            if i + 1 == v:
                assert len(hits) == q + 1
                return hits
    raise ValueError(f"No transitive polynomial found at q={q}")


def check(q):
    n = q*q + q + 1
    points = projective_orbit(q)
    # Each ordered nonzero difference occurs exactly once modulo n.
    # A positive-step integer triple would use its first difference twice.
    counts = [0] * n
    for x in points:
        for y in points:
            if x != y:
                counts[(x-y) % n] += 1
    assert counts == [0] + [1] * (n - 1)
    p = 2*n + 1
    while not prime(p):
        p += 1
    f = np.zeros(p)
    f[1:n+1] = -len(points)/n
    f[points] += 1
    mass = np.abs(np.fft.fft(f)/p)**2
    expected = len(points)*(1-len(points)/n)/p
    assert abs(mass.sum()-expected) <= 1e-12 * expected
    j = np.arange(p)
    outside = np.ones(p, dtype=bool)
    for d in (1, 2):
        r = d*j % p
        outside &= 2*(n//16)*np.minimum(r, p-r) > p
    ratio = (mass[outside].max()/len(points))**0.5*p
    fraction = mass[outside].sum()/expected
    print(f"{q}\t{n}\t{len(points)}\t{p}\t{ratio:.6f}\t{fraction:.6f}")


if __name__ == "__main__":
    print("q\tN\tcard\tp\tmax_minor_times_p_over_sqrt_card\tminor_energy_fraction")
    for q in (7, 13, 31, 61, 97, 127, 193):
        check(q)
