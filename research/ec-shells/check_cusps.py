"""Finite checks for many-cusps.md. Run with python-flint 0.9.0."""
from collections import Counter
from csv import DictReader
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import gcd, isqrt
from pathlib import Path

from flint import fmpz_mat, fmpz_poly


def divisors(n):
    return [k for k in range(1, n + 1) if n % k == 0]


def totient(n):
    return sum(gcd(a, n) == 1 for a in range(n))


def degree(n):
    phi = {d: totient(d) for d in divisors(n)}
    j2 = sum((n // d) * phi[d] * phi[n // d] for d in phi)
    diff = j2 - sum(phi[d] * phi[n // d] for d in phi)
    assert diff % 16 == 0
    return diff // 16


def generator(root, n):
    # Generator of the kernel of u+iv -> u+root*v mod n.
    for y in range(isqrt(n) + 1):
        x = isqrt(n - y*y)
        for r in (x, -x):
            if r*r + y*y == n and (r + root*y) % n == 0:
                return r, y
    raise AssertionError((root, n))


def representative(x):
    return x - (x + Fraction(1, 2)).__floor__()


def nearest(root, n, z):
    # Fractional coordinates of z/varpi - (1+i)/2.
    x, y = generator(root, n)
    u = representative(Fraction(z*x, n) - Fraction(1, 2))
    v = representative(Fraction(-z*y, n) - Fraction(1, 2))
    return u, v


def check_phases(root, n, counts):
    # Enumerate the odd-norm cosets independently of the nearest-point rule.
    minimum = {}
    b = isqrt(n)
    for u, v in product(range(-b, b + 1), repeat=2):
        norm = u*u + v*v
        if norm % 2 and norm <= n:
            label = (u + root*v) % n
            minimum[label] = min(minimum.get(label, n + 1), norm)
    assert len(minimum) == n
    for z in range(n):
        u, v = nearest(root, n, z)
        assert 2*n*(u*u + v*v) == minimum[(1 - root)*z % n]
        counts['cosets'] += 1
    px, py = generator(root, n)
    for g in divisors(n):
        if g**3 > n:
            continue
        m = n // g
        gx, gy = generator(root, g)
        coefficient = gx - gy
        assert gcd(coefficient, g) == 1
        for a0 in range(1, n):
            if gcd(a0, n) != g:
                continue
            a = a0 if a0 % 2 else a0 + n
            label = (gx + root*gy) % n
            target = (label * pow(1 - root, -1, n)) % n
            assert target % g == 0
            z0 = ((target // g) * pow(a // g, -1, m)) % m
            assert min(minimum[(1 - root)*a*z % n] for z in range(m)) == g
            counts['first_columns'] += 1
            frequencies = set()
            for b0 in range(g):
                if gcd(g, b0) != 1:
                    continue
                b = 2*b0
                while gcd(a, b) != 1:
                    b += 2*g
                assert gcd(a, b) == 1
                frequencies.add((b//2)*coefficient % g)
                phases = []
                for k in range(g):
                    z = z0 + k*m
                    u, v = nearest(root, n, a*z)
                    assert 2*n*(u*u + v*v) == g
                    phase = -Fraction(a*b*z*z, 2*n) + b*z*(px*u - py*v)/n
                    phases.append(phase)
                    predicted = Fraction((b//2)*coefficient*k, g)
                    assert (phase - phases[0] - predicted).denominator == 1
                    counts['leading_phases'] += 1
            assert len(frequencies) == totient(g)


def check_lattices(root, n, counts):
    # Direct counts, including noncoprime pairs of first columns.
    for a, b in product(range(n), repeat=2):
        delta = gcd(a, b, n)
        pairs = Counter(((1-root)*a*z % n, (1-root)*b*z % n)
                        for z in range(n))
        assert len(pairs)*delta == n and set(pairs.values()) == {delta}
        counts['pair_multiplicities'] += 1


def check_sublattices(root, n, counts):
    x, y = generator(root, n)
    for b in divisors(n):
        u, v = generator(root, b)
        assert (x*u + y*v) % b == (y*u - x*v) % b == 0
        c, d = (x*u + y*v)//b, (y*u - x*v)//b
        assert c*c + d*d == n//b
        assert gcd(c + root*d, n) == n//b
        # Every integer point in the image sublattice can be divided by beta.
        for r, s in product(range(-12, 13), repeat=2):
            if (r + root*s) % (n//b):
                continue
            w, z = r*c + s*d, s*c - r*d
            assert w % (n//b) == z % (n//b) == 0
            w, z = w//(n//b), z//(n//b)
            assert (w*w + z*z)*(n//b) == r*r + s*s
            assert ((w + root*z)*(c + root*d) - (r + root*s)) % n == 0
            counts['scaled_points'] += 1


def check_jets(root, n, h, end, counts):
    # The full matrix can be formed for these small values of j=floor(h/2).
    j = h//2
    deg = j*degree(n)
    limit = max(deg, end)
    coefficients = [[0]*(limit + 1) for _ in range(n)]
    r = isqrt(limit)
    for x, y in product(range(-r, r + 1), repeat=2):
        w = x*x + y*y
        if w <= limit:
            coefficients[(x + root*y) % n][w] += 1
    factors = [fmpz_poly(v) for v in coefficients]
    branches = sorted({min(a*b % n for b in (1, -1, root, -root))
                       for a in range(n) if gcd(a, n) == 1})
    assert 4*len(branches) == totient(n)
    labels = sorted({min(a*b % n for b in (1, -1, root, -root))
                     for a in range(n)})
    rows = list(combinations_with_replacement(labels, j))

    def expanded(a, cutoff):
        for row in rows:
            p = fmpz_poly([1])
            for z in row:
                p = p.mul_low(factors[a*z % n], cutoff + 1)
            yield [int(p[i]) for i in range(cutoff + 1)]

    dimension = fmpz_mat(list(expanded(1, deg))).rank()
    defect = deg + 1 - dimension
    assert defect >= 0
    blocks = [[] for _ in rows]
    for t, a in enumerate(branches, 1):
        block = list(expanded(a, end))
        assert 2*fmpz_mat(block).rank() <= end + 2
        for row, piece in zip(blocks, block, strict=True):
            row.extend(piece)
        joint = fmpz_mat(blocks).rank()
        assert min(deg + 1, t*(end + 1)) - defect <= joint
        assert 2*joint <= t*(end + 2)
        counts['joint_jet_ranks'] += 1


def main():
    counts = Counter()
    samples = (5, 13, 17, 25, 37, 65, 85, 125, 169, 221, 325, 625, 845, 1105)
    for n in samples:
        roots = [a for a in range(n) if (a*a + 1) % n == 0]
        assert roots
        for root in roots[:2]:
            check_phases(root, n, counts)
            check_sublattices(root, n, counts)
            if n <= 85:
                check_lattices(root, n, counts)
    with Path(__file__).with_name('results.csv').open() as stream:
        for record in DictReader(stream):
            n, h, end = (int(record[k]) for k in ('B', 'h', 'cutoff'))
            if h >= 2:
                check_jets(isqrt(n - 1), n, h, end, counts)
    print("B =", *samples)
    for name in sorted(counts):
        print(name, counts[name])
    print("all finite checks passed")


if __name__ == '__main__':
    main()
