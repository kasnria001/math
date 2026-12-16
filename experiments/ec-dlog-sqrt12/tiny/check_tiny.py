#!/usr/bin/env python3
"""Check the tiny C program against the repository cases and affine addition."""

from pathlib import Path
from runpy import run_path
import subprocess
import sys


EXE = Path(sys.argv[1] if len(sys.argv) > 1 else "tiny_ec").resolve()
CASES = Path(__file__).resolve().parents[2] / "ec-dlog-lean" / "check_examples.py"


def run(*args, invalid=False):
    result = subprocess.run([EXE, *map(str, args)], capture_output=True,
                            text=True, timeout=5)
    if invalid:
        if result.returncode != 2 or result.stdout or not result.stderr:
            raise AssertionError((args, result))
        return
    if result.returncode or result.stderr:
        raise AssertionError((args, result))
    return result.stdout.splitlines()


def check(actual, expected, case):
    if actual != expected:
        raise AssertionError((case, actual, expected))


def encode(p, digits):
    return sum(x * p**j for j, x in enumerate(digits))


def point(t):
    return "O" if t is None else f"{t[0]},{t[1]}"


def published_cases():
    for name, p, f, a, base, target, expected in run_path(str(CASES))["CASES"]:
        def code(x):
            return x if isinstance(x, int) else encode(p, x)

        def label(t):
            return point(None if t is None else tuple(map(code, t)))

        q = p**(len(f) - 1)
        size, order, index = expected[:3]
        header, answer = run(q, *map(code, a), label(base), label(target))
        coeffs = ",".join(map(str, f))
        check(header, f"q={q} p={p} modulus={coeffs} points={size} ordP={order}", name)
        value = "none" if index is None else str(index)
        check(answer.split()[:2], [f"Q={label(target)}", f"i={value}"], name)
        print(f"PASS  {name}: q={q}, order={order}, i={value}")


def field(p, q, modulus):
    """Independent field tables via repeated addition and multiplication by Z."""
    plus = [[0] * q for _ in range(q)]
    for a in range(q):
        for b in range(q):
            plus[a][b] = p * plus[a//p][b//p] + (a % p + b % p) % p
    neg = [row.index(0) for row in plus]
    times = [[0] * q for _ in range(q)]
    tail = encode(p, modulus[:-1])
    for a, row in enumerate(times):
        for b in range(1, q):
            if b % p:
                row[b] = plus[row[b-1]][a]
            else:
                high, v = divmod(p * row[b//p], q)
                for _ in range(high):
                    v = plus[v][neg[tail]]
                row[b] = v
    inv = [None] + [row.index(1) for row in times[1:]]
    return plus, times, neg, inv


def check_field(p, q):
    # Smooth in odd characteristic: y²=x³+t*x. In characteristic 2: y²+xy=x³+t.
    t = p if q > p else 1
    coeffs = (1, 0, 0, 0, t) if p == 2 else (0, 0, 0, t, 0)
    header = run(q, *coeffs, "O", "O")[0]
    f = tuple(map(int, header.split()[2].split("=")[1].split(",")))
    check((p**(len(f)-1), f[-1], all(0 <= c < p for c in f)), (q, 1, True), q)
    add, mul, neg, inv = field(p, q, f)
    points = [None]
    for x in range(q):
        for y in range(q):
            left, right = mul[y][y], mul[mul[x][x]][x]
            if p == 2:
                left, right = add[left][mul[x][y]], add[right][t]
            else:
                right = add[right][mul[t][x]]
            if left == right:
                points.append((x, y))

    def plus(a, b):
        # Use the affine formula for the third intersection, independently
        # of the C program's grouping by lines. Here a2 = a3 = 0.
        if a is None or b is None:
            return b if a is None else a
        x, y = a
        u, v = b
        a1, _, _, a4, _ = coeffs
        top, bottom = add[v][neg[y]], add[u][neg[x]]
        if a == b:
            top = add[add[mul[3 % p][mul[x][x]]][a4]][neg[mul[a1][y]]]
            bottom = add[add[y][y]][mul[a1][x]]
        if not bottom:
            return None
        m = mul[top][inv[bottom]]
        xx = add[mul[m][add[m][a1]]][neg[add[x][u]]]
        yy = add[mul[m][add[x][neg[xx]]]][neg[add[y][mul[a1][xx]]]]
        return xx, yy

    # Exercise the long form in C. In the reference equation substitute
    # X = x+1, Y = y+X. Infinity stays fixed and (X,Y) maps to (X-1,Y-X).
    h, _, _, a, b = coeffs
    long_form = ((2+h) % p, (2-h) % p, (2+h) % p,
                 add[(1-2*h) % p][a], add[add[a][b]][neg[h]])

    def transform(pt):
        if pt is None:
            return None
        x, y = pt
        return add[x][neg[1]], add[y][neg[x]]

    # The C program prints O first, then the new coordinates in sorted order.
    points.sort(key=lambda pt: transform(pt) or (-1, -1))
    for base in points:
        orbit, cur = {}, None
        while cur not in orbit:
            orbit[cur] = len(orbit)
            cur = plus(base, cur)
        check(cur, None, (q, base))
        args = (q, *long_form, point(transform(base)), "all")
        lines = run(*args)
        check(len(lines), len(points) + 1, args)
        check(lines[0].split()[-2:], [f"points={len(points)}", f"ordP={len(orbit)}"], args)
        for target, line in zip(points, lines[1:]):
            i = orbit.get(target, "none")
            nxt = point(transform(plus(base, target)))
            check(line, f"Q={point(transform(target))} i={i} P+Q={nxt}", args)
    return len(points)**2


def main():
    published_cases()
    check(run(2, 0, 0, 1, 1, 1, "O", "all"),
          ["q=2 p=2 modulus=0,1 points=1 ordP=1", "Q=O i=0 P+Q=O"],
          "no affine points")
    check(run(17, 2, 2, "5,1", "0,6")[1], "Q=0,6 i=7 P+Q=13,7", "short")
    check(run(5, 4, 0, "0,0", "1,0")[1], "Q=1,0 i=none P+Q=4,0", "subgroup")
    fields = {}
    for p in range(2, 128):
        if all(p % d for d in range(2, p)):
            q = p
            while q <= 127:
                fields[q] = p
                q *= p
    pairs = sum(check_field(p, q) for q, p in sorted(fields.items()))
    print(f"PASS  {len(fields)} fields, one curve per field, {pairs} ordered pairs")
    for q in range(129):
        if q not in fields:
            run(q, 1, 1, "O", "O", invalid=True)
    for args in ("", "17 0 0 O O", "2 1 1 O O", "17 17 1 O O", "17 -1 1 O O",
                 "17 2 2 1,1 O", "17 2 2 O 1,1", "17 2 2 O 0,17",
                 "17 2 2 O 0,", "17 2 2 O 0,6x", "99999999999999 1 1 O O"):
        run(*args.split(), invalid=True)
    print("PASS  invalid sizes, singular curves, off-curve points and malformed inputs")


if __name__ == "__main__":
    main()
