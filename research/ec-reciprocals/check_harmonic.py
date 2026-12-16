"""Integer certificate for the three-coordinate obstruction, Python 3.10+."""

from itertools import combinations_with_replacement
from math import isqrt

P = 13
N = 256
RELATION = (-80, 3900, -13299, -35241, -21801, -57018, 123539)


def moments(bound):
    """Sum over one representative per orbit of multiplication by i."""
    rows = [[0] * (bound + 1) for _ in range(8)]
    for x in range(1, isqrt(bound) + 1):
        for y in range(isqrt(bound - x*x) + 1):
            norm = x*x + y*y
            a, b = x*x - y*y, 2*x*y
            a, b = a*a - b*b, 2*a*b
            re, im = 1, 0
            for j in range(1, 8):
                re, im = re*a - im*b, im*a + re*b
                rows[j][norm] += re
    return rows


def multiply(a, b):
    out = [0] * len(a)
    for i, x in enumerate(a):
        if x:
            for j in range(len(a) - i):
                out[i+j] += x * b[j]
    return out


def valuation(a):
    assert a
    v = 0
    while a % P == 0:
        v += 1
        a //= P
    return v


def main():
    forms = moments(N)
    triples = [xyz for xyz in combinations_with_replacement(range(1, 8), 3)
               if sum(xyz) == 9]
    assert len(triples) == len(RELATION)
    coefficients = [0] * (N + 1)
    for triple, c in zip(triples, RELATION):
        x, y, z = triple
        row = multiply(multiply(forms[x], forms[y]), forms[z])
        coefficients = [v+c*w for v, w in zip(coefficients, row)]
        t = sum((4*i-1)//P for i in triple)
        print(triple, c, "v_13 =", valuation(c), "t =", t)
        if triple == (3, 3, 3):
            assert valuation(c) == 2 and c // P**2 % P == 3
        else:
            assert valuation(c) + t >= 2
    assert 2*N >= 39 and not any(coefficients)
    print(f"identity checked through degree {N}, valence threshold 39/2")
    print("forced target residue 0 mod 13, required residue -1 mod 13")


if __name__ == "__main__":
    main()
