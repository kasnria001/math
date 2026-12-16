"""Exact small-instance shell cutoffs. Requires python-flint 0.9.0."""
from itertools import combinations_with_replacement
from math import isqrt
from flint import fmpz_mat, fmpz_poly


def cutoff(a, h):
    """Return the row count and minimum solvable degree for B=a^2+1."""
    b = a*a + 1
    bound = 4*h*b*b//3
    radius = isqrt(bound)
    counts = [[0]*(bound+1) for _ in range(b)]
    for x in range(-radius, radius+1):
        for y in range(-radius, radius+1):
            j = x*x + y*y
            if j <= bound:
                counts[(x+a*y) % b][j] += 1
    factors = [fmpz_poly(list(z)) for z in sorted(set(map(tuple, counts)))]
    rows = []
    # Permuting coordinates does not change the product.
    for indices in combinations_with_replacement(range(len(factors)), h):
        product = fmpz_poly([1])
        for i in indices:
            product = product.mul_low(factors[i], bound+1)
        rows.append(product)

    def solvable(n):
        matrix = [[int(q[j]) for j in range(n+1)] for q in rows]
        augmented = [row + [1] for row in matrix]
        return fmpz_mat(matrix).rank() == fmpz_mat(augmented).rank()

    high = 1
    while high < bound and not solvable(high):
        high = min(bound, 2*high)
    assert solvable(high)
    low = -1
    while high-low > 1:
        mid = (low+high)//2
        if solvable(mid):
            high = mid
        else:
            low = mid
    assert solvable(high) and high > 0 and not solvable(high-1)
    return len(rows), high


if __name__ == "__main__":
    print("B,h,rows,cutoff,within_hB_to_7_over_4")
    for a, maximum in [(2, 10), (4, 6), (6, 4), (8, 3), (10, 2)]:
        for h in range(1, maximum+1):
            b = a*a+1
            rows, degree = cutoff(a, h)
            print(b, h, rows, degree, degree**4 <= h**4*b**7, sep=",", flush=True)
