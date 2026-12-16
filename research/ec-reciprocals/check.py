"""Small independent checks. Run with Python 3.10 or later and no packages."""
from __future__ import annotations

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, prod
from random import Random


def integer_binomial(n, d):
    if n < 0:
        return (-1)**d * comb(-n + d - 1, d)
    return comb(n, d)


def coefficient(p, r, correlated=False):
    m = len(r)
    bound = p // 2
    d = m * (p - 2)
    value = 0
    for k in product(range(-bound, bound + 1), repeat=m):
        if correlated and sorted(map(abs, k)) == [1, 2]:
            k = tuple(x * (1 + p) if abs(x) == 1 else x for x in k)
        value += prod(k) * integer_binomial(sum(x*y for x, y in zip(k, r)), d)
    return value * (-1)**m % p


def power_moment(p, r):
    m = len(r)
    d = m * (p - 2)
    c = factorial(d) // factorial(p - 2)**m
    total = sum(prod(k) * pow(sum(x*y for x, y in zip(k, r)), d, p**m)
                for k in product(range(p), repeat=m)) % p**m
    divisor = p**(m - 1)
    assert total % divisor == 0 and c % divisor == 0
    return (total // divisor) * pow((-1)**m * (c // divisor), -1, p) % p


def partitions(total, length, smallest=1):
    if length == 1:
        if total >= smallest:
            yield (total,)
        return
    for j in range(smallest, total // length + 1):
        for tail in partitions(total - j, length - 1, j):
            yield (j,) + tail


def check_conditions(p, m):
    @cache
    def moment(j):
        return sum(pow(a, j, p**m) for a in range(p)) % p**m

    count = 0
    for js in partitions(m*(p-1), m):
        t = sum((j - 1)//p for j in js)
        exact = prod(moment(j) for j in js)
        expected = (-1)**m if js == (p - 1,)*m else 0
        assert t < m and (exact - expected) % p**(1 + t) == 0
        count += 1
    return count


def check_grouped_weights():
    # The frequency sums stay rational up to the last Fourier contraction.
    # These toy tests fix all axes of a nonempty subset. Negative r are allowed.
    count = 0
    p = 13
    for m in (1, 2, 3):
        domain = [r for r in product(range(-5, 6, 2), repeat=m)
                  if sum(x*x for x in r) <= 25]
        inverse = {r: power_moment(p, r) for r in domain}
        for scale in (1, 4):
            exact = defaultdict(Fraction)
            modular = defaultdict(int)
            for x in range(-3, 5):
                y = (x, 3 - 2*x, x - 7)
                weight = (7*x*x + 2) % 11 - 6
                for r in domain:
                    J = sum(u*u for u in r)
                    V = sum(u*(2*v + 1)*scale for u, v in zip(r, y)) % 16
                    exact[J, V] += Fraction(weight, prod(r))
                    modular[J, V] += weight * inverse[r]
            for key, q in exact.items():
                assert (modular[key]*q.denominator - q.numerator) % p == 0
                count += 1
    return count


def main():
    rng = Random(20261216)
    cases = errors = constraints = 0
    for p, max_m in ((5, 2), (7, 3), (11, 4), (13, 3), (17, 2), (19, 2)):
        for m in range(1, max_m + 1):
            for _ in range(6):
                r = tuple(rng.choice((1, -1)) * rng.randrange(1, p) for _ in range(m))
                expected = pow(prod(r), -1, p)
                assert coefficient(p, r) == expected
                assert power_moment(p, r) == expected
                cases += 1
        for m in range(1, min(6, (p - 1)//2) + 1):
            constraints += check_conditions(p, m)
    for p in range(11, 128, 2):
        if any(p % i == 0 for i in range(3, p, 2)):
            continue
        good = coefficient(p, (1, 1))
        bad = coefficient(p, (1, 1), True)
        assert good == 1 and (bad - good) % p == 16 % p
        errors += 1
    print(f"reciprocal tests (both formulas): {cases}")
    print(f"standard-box moment congruences: {constraints}")
    print(f"grouped signed rational sums: {check_grouped_weights()}")
    print(f"symmetric carry counterexamples, change = 16 mod p: {errors}")


if __name__ == "__main__":
    main()
