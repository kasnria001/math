"""Integer Laurent division and a signed-cone factorization. No field or CAS."""
from collections import Counter
from math import isqrt


def tri(i):
    return i*(i-1)//2


def sign(i):
    return 1-2*(i % 2)


def terms(r, K):
    rho = isqrt(2*K//r)+2
    return [(r*tri(j), j, sign(j)) for j in range(-rho, rho+1) if r*tri(j) <= K]


def divide(a, c, r, K):
    """Compute theta(Z^a,t^c) / theta(Z,t^r) coefficient by coefficient."""
    rows = [Counter() for _ in range(K+1)]
    for e, j, v in terms(c, K):
        rows[e][a*j] += v
    denom = terms(r, K)
    for e, row in enumerate(rows):
        for w, i, v in denom:
            if 0 < w <= e:
                for u, value in rows[e-w].items():
                    row[u+i] -= v*value
        h, acc = {}, 0
        if row:
            for j in range(min(row), max(row)+1):
                acc += row[j]
                if acc:
                    h[j] = acc
        assert acc == 0
        rows[e] = h
    return rows


def with_lambda(rows, r, K):
    out = Counter()
    for w, i, v in terms(r, K):
        for e in range(K+1-w):
            for j, h in rows[e].items():
                out[e+w, j] -= i*v*h
    return {u: v for u, v in out.items() if v}


def ceil_div(u, v):
    return -(-u//v)


def cone(a, c, r, K, counts):
    assert (r*a) % c == 0
    d = r*a//c
    D = a*d-1
    out = Counter()
    W_max = isqrt((8*K+c)*D//r)
    for w in range(ceil_div(a-1-W_max, 2), (a-1+W_max)//2+1):
        W = 2*w-a+1
        budget = (8*K+c)*D*D - r*D*W*W
        X_max = isqrt(budget//c)
        for i in range(ceil_div(D+d*W-X_max, 2*D), (D+d*W+X_max)//(2*D)+1):
            X = D*(2*i-1)-d*W
            Y_max = isqrt(a*a*X*X+(budget-c*X*X)//r)-a*abs(X)
            k = w-a*i
            for j in range(ceil_div(W-Y_max, 2*D), (W+Y_max)//(2*D)+1):
                Y = 2*D*j-W
                coeff = int(Y >= 0)-int(X >= 0)
                if not coeff:
                    continue
                e = c*tri(i)+r*(tri(j+1)+j*k)
                assert 0 <= e <= K and X*Y <= 0
                assert (8*e+c)*D*D == r*D*W*W+c*X*X+r*(Y*Y-2*a*X*Y)
                ii, jj = 1+2*d*j-i, -1-2*k-j
                assert sign(i) != sign(ii) and sign(j) != sign(jj)
                assert e == c*tri(ii)+r*(tri(j+1)+j*(w-a*ii))
                assert e == c*tri(i)+r*(tri(jj+1)+jj*k)
                out[e, w] += coeff*sign(i+j)
                counts["terms"] += 1
                counts["zero X"] += (X == 0)
                counts["zero Y"] += (Y == 0)
    return {u: v for u, v in out.items() if v}


def multiply(A, B, b, K):
    out = [Counter() for _ in range(K+1)]
    for i, f in enumerate(A):
        for j, g in enumerate(B[:K+1-i]):
            for u, v in f.items():
                for w, r in g.items():
                    out[i+j][u+b*w] += v*r
    return [{u: v for u, v in f.items() if v} for f in out]


def run():
    totals = Counter()
    for K, moduli in [(20, range(2, 12)), (60, range(2, 23)), (120, [3, 7, 13, 20, 29])]:
        for b in moduli:
            A = divide(b, b, 1, K)
            B = divide(1, 1, b, K)
            for pars, rows in [((b, b, 1), A), ((1, 1, b), B)]:
                rhs = with_lambda(rows, pars[2], K)
                assert rhs == cone(*pars, K, totals), (pars, K)
                totals["nonzero"] += len(rhs)
            assert multiply(A, B, b, K) == divide(b, 1, 1, K)
            for j in range(b):
                e = tri(j+1)
                assert all(j not in row for row in B[:e])
                if e <= K:
                    assert B[e][j] == sign(j)
                    totals["initial terms"] += 1
            totals["products"] += 1
    print(dict(sorted(totals.items())))
    print("PASS")


if __name__ == "__main__":
    run()
