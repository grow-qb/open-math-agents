"""Finite cross-checks of signed counts, fixed-step matching and deletion.

The test intervals have small lengths. The Fourier constants in the main
theorem apply to much larger scales; no numerical test here certifies them.
"""
from itertools import combinations


def starts(mask, d):
    return mask & (mask >> d) & (mask >> (2*d))


def unrestricted_signed_count(points, q, b, n):
    return sum(x != y and (y-x) % q == 0 and b*abs(y-x) <= n and 2*y-x in points
               for x in points for y in points)


def greedy_packing(mask, directions):
    left, packing = mask, []
    for d in directions:
        current = starts(left, d)
        while current:
            bit = current & -current
            triple = bit | (bit << d) | (bit << (2*d))
            packing.append(triple)
            left ^= triple
            current = starts(left, d)
    return left, packing


def main():
    count_tests = matching_tests = packing_tests = 0
    for n in range(1, 13):
        for mask in range(1 << n):
            points = {i+1 for i in range(n) if mask & (1 << i)}
            four_free = not any(starts(mask, d) & (mask >> (3*d)) for d in range(1, n))
            for q, b in ((1, 1), (1, 2), (2, 2), (3, 1), (6, 2)):
                k = n // (b*q)
                dirs = tuple(q*i for i in range(1, k+1))
                signed = unrestricted_signed_count(points, q, b, n)
                assert signed == 2*sum(starts(mask, d).bit_count() for d in dirs)
                if mask == (1 << n)-1 and b >= 2:
                    assert signed == 2*k*n-2*q*k*(k+1)
                count_tests += 1
                if four_free:
                    for d in dirs:
                        heads = starts(mask, d)
                        vertices = [((1 << i) | (1 << (i+d)) | (1 << (i+2*d)))
                                    for i in range(n) if heads & (1 << i)]
                        assert all(a & c == 0 for a, c in combinations(vertices, 2))
                        matching_tests += 1
                left, packing = greedy_packing(mask, dirs)
                assert all(a & c == 0 for a, c in combinations(packing, 2))
                assert all(starts(left, d) == 0 for d in dirs)
                assert left.bit_count()+3*len(packing) == mask.bit_count()
                packing_tests += 1
    print(f"{count_tests} signed-count identities; {matching_tests} fixed-step matchings; "
          f"{packing_tests} deletion certificates.")


if __name__ == "__main__":
    main()
