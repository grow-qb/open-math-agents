"""Check Fourier signs, triangular normalization and the two parameter thresholds."""
from cmath import exp
from fractions import Fraction
from math import pi
from random import Random

def transform(f):
    p = len(f)
    return [sum(z * exp(-2j*pi*k*x/p) for x, z in enumerate(f))/p for k in range(p)]

def progression_mean(w, f, g, h):
    p = len(w)
    return sum(w[d] * f[x] * g[(x+d) % p] * h[(x+2*d) % p]
               for x in range(p) for d in range(p)) / p**2

def frequency_mean(w, f, g, h):
    p = len(w)
    return sum(w[t] * f[(k+t) % p] * g[(-2*k-t) % p] * h[k]
               for t in range(p) for k in range(p))

def run():
    random = Random(142)
    cases = 0
    for p in (7, 13, 17, 23, 31):
        for m in (2, 3, 5):
            if 2*m >= p:
                continue
            for stride in (1, 2, p-1):
                triangular = [0.0]*p
                for i in range(m):
                    for j in range(m):
                        triangular[stride*(i-j) % p] += 1/m
                spectrum = transform(triangular)
                assert max(abs(z.imag) for z in spectrum) < 1e-11
                assert min(z.real for z in spectrum) >= -1e-11
                assert abs(sum(spectrum)-1) < 1e-11
                assert abs(sum(triangular)-m) < 1e-11
                def sample():
                    return [complex(random.uniform(-1, 1), random.uniform(-1, 1)) for _ in range(p)]
                f, g, h = sample(), sample(), sample()
                for weight in (triangular, sample()):
                    spatial = progression_mean(weight, f, g, h)
                    spectral = frequency_mean(*(transform(v) for v in (weight, f, g, h)))
                    assert abs(spatial-spectral) < 1e-10
                    cases += 1
    # m=3^k; occupy m+s for every ternary 0,1-digit integer s of k digits.
    # The ternary-digit argument excludes any nondiagonal integer midpoint.
    k = 17
    m = 3**k
    mass_numerator = 2**(k-2)*(3*m+1)
    beta = Fraction(mass_numerator, m*m)
    assert beta**2*m >= 64
    assert Fraction(8, 10**5)*16*700 <= 1
    assert Fraction(1, 8)-28*64*Fraction(49, 10**9) >= Fraction(1, 10)
    assert Fraction(9, 100)-1/Fraction(625, 2) >= Fraction(1, 24)
    print(f"{cases} Fourier identities checked. The 0,1-ternary example gives beta²m={float(beta**2*m):.4f}.")

if __name__ == "__main__":
    run()
