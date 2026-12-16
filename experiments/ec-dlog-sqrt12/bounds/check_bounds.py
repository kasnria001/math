#!/usr/bin/env python3
"""Exact algebra and integer enclosures for the *cost expressions* in README.md."""

from math import isqrt

from sympy import Poly, symbols


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def check_scan():
    # Cover every H >= 16, u >= v >= 1, w >= 1 by nonnegative indeterminates.
    h, x, y, z = symbols("h x y z")
    H, v, w = h + 16, y + 1, z + 1
    u = v + x
    F = H * ((H * (u + v) + 1) * (1 + H * (v + 1))
             + H * v * (H * w + 1) * (1 + H))
    a = 5*H**3 + 5*H**2 + H
    b = H**4 + H**3
    for name, gap in (
        ("split scan bound", a*u*v + b*v*w - F),
        ("outer coefficient", H**4 - a),
        ("uniform scan bound", b*(u*v + v*w) - F),
        ("comparison with H^5", H**5 - b),
    ):
        poly = Poly(gap, h, x, y, z, domain="ZZ")
        require(all(c >= 0 for c in poly.coeffs()), name)
        print(f"PASS  {name}: {len(poly.terms())} nonnegative monomials")

    # At u=v=1, F = a + b*w, so b is necessary when w tends to infinity.
    require(Poly((F - a - b*w).subs({x: 0, y: 0}), h, z).is_zero, "sharpness")
    print("PASS  exact identity at u=v=1")


def ceil_div(a, b):
    return (a + b - 1) // b


def ceil_sqrt(n):
    return 1 + isqrt(n - 1)


def residual_bounds(m, scale):
    """Enclose scale*(log2(work(n))/sqrt(n) - sqrt(12*m)) for n=2**m.

    No evaluation of B, Y or work(n) is necessary, even for huge n.
    """
    n = 1 << m
    a = ceil_sqrt(n)
    d = ceil_sqrt(ceil_div(12*n, m))
    g = ceil_div(a, d)
    k = ceil_div(n, 2*a)
    require((d-1)**2 * m < 12*n <= d*d*m, "dimension")
    require((g-1)*d < a <= g*d, "grouping")
    require((k-1)*2*a < n <= k*2*a, "radix")

    # 2k < log2(B) < 2k+1. Work in doubled exponents to avoid fractions.
    def main_term(t):
        return max(20*g*t, 12*g*t + m*d)

    low = main_term(2*k)
    high = main_term(2*k + 1) + 2  # log2(sum) <= max(logs) + 1
    root = isqrt(n * scale**2)
    center = isqrt(12*m * scale**2)
    left = low * scale**2 // (2 * (root + 1)) - (center + 1)
    right = ceil_div(high * scale**2, 2 * root) - center
    require(left <= right, "enclosure")
    return left, right, g


def check_rounding():
    # Verify two subsequences and one intermediate accumulation value.
    scale = 10**6
    print("j      m         g     interval for the normalized remainder")
    for j in (2, 4, 8, 16, 32, 64):
        for m, target in ((12*j*j, 0), (12*j*j + 1, 6), (3*(2*j+1)**2, 3)):
            left, right, g = residual_bounds(m, scale)
            require(g == j + int(target != 0), "ceiling on sample")
            require(right >= 0, "interval contradicts analytic lower bound")
            left = max(left, 0)  # the square identity in the note
            require(max(abs(left - target*scale), abs(right - target*scale))
                    <= scale//j, "sample outside stated tolerance")
            print(f"{j:2}  {m:6}  {g:8}     [{left/scale:.6f}, {right/scale:.6f}]")


if __name__ == "__main__":
    check_scan()
    check_rounding()
