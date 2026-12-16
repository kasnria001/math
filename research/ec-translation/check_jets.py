"""Independent finite checks of jets.md, including orders >= characteristic."""
from collections import deque
from functools import cache
from itertools import product
from math import comb
from random import Random


def act(s, x):
    return tuple((1 if a > 0 else -1) * x[abs(a)-1] for a in s)


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y, strict=True))


def add(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


def mul(k, x):
    return tuple(k*a for a in x)


def inverse(s):
    ret = [0]*len(s)
    for i, a in enumerate(s, 1):
        ret[abs(a)-1] = i if a > 0 else -i
    return tuple(ret)


def center_or_loop(pairs):
    """Solve for twice the center, or return a cycle with nonzero sum."""
    h = len(pairs[0][0])
    rows = list(range(1, h+1))+list(range(-h, 0))
    edges = {r: [] for r in rows}
    for b, c, s in pairs:
        delta = sub(b, act(s, c))
        for r in rows:
            j = abs(r)-1
            q = s[j] if r > 0 else -s[j]
            cost = delta[j] if r > 0 else -delta[j]
            edges[r].append((q, cost))
            edges[q].append((r, -cost))
    pot = {}
    for start in rows:
        if start in pot:
            continue
        pot[start] = 0
        queue = deque([start])
        while queue:
            r = queue.popleft()
            for q, k in edges[r]:
                expected = pot[r]-k
                if q not in pot:
                    pot[q] = expected
                    queue.append(q)
                elif pot[q] != expected:
                    return None
    doubled = tuple(pot[j]-pot[-j] for j in range(1, h+1))
    for b, c, s in pairs:
        assert sub(mul(2, b), doubled) == act(s, sub(mul(2, c), doubled))
    return doubled


@cache
def binom(n, k):
    return comb(n, k) if n >= 0 else (-1)**k*comb(k-n-1, k)


def moment(x, e):
    v = 1
    for t, u in zip(x, e, strict=True):
        v *= binom(t, u)
    return v


def indices(h, m):
    if h == 0:
        yield ()
        return
    for j in range(m+1):
        for rest in indices(h-1, m-j):
            yield (j,)+rest


def rotation(r, sign):
    return tuple(sign*(1+(j+r) % 4) for j in range(4))


def test_moments():
    rng = Random(812833)
    h = 4
    perms = [rotation(r, sign) for r, sign in product(range(h), (-1, 1))]
    checks = leading = odd_center = low_terms = at_characteristic = 0
    for m in range(1, 13):
        for p in (3, 5, 11, 101):
            modulus = 1_000_001
            # L is the diagonal. The anchor is far larger than the modulus.
            offset = mul(modulus, (10**16, -11, 19, 3))
            start = (1, 0, 1, 0)
            anchor = add(offset, start)
            assert modulus > 2*h*4*100*200  # maximal order in +/- C_4 is 4
            prs = []
            for trial in range(3):
                s = perms[0] if trial == 0 else rng.choice(perms)
                u = tuple(rng.randint(-2, 2) for _ in range(3))
                u += (-sum(u),)
                mid = (1,)*4
                for j in range(m+1):
                    b0 = add(start, mul(j, u))
                    c0 = act(inverse(s), b0)
                    if s[0] < 0:
                        c0 = add(c0, mid)
                    assert sum(b0) == sum(c0) == 2
                    b, c = add(offset, b0), add(offset, c0)
                    for vec in (sub(b, anchor), sub(c, anchor)):
                        assert sum(vec) == 0 and sum(t*t for t in vec) <= 100**2
                    assert len(set(t % modulus for t in sub(b, act(s, c)))) == 1
                    prs.append((b, c, s, (trial+1)*(-1)**(m-j)*comb(m, j)))
            z = center_or_loop([(b, c, s) for b, c, s, _ in prs])
            assert z is not None and all(t % 2 for t in z)
            odd_center += 1
            # Check the complete low-degree condition over the integers.
            # Translation by anchor changes no vanishing lower moment.
            for e in indices(h, m-1):
                assert not sum(a*(moment(sub(b, anchor), e)-moment(sub(c, anchor), e))
                               for b, c, _, a in prs)
                low_terms += 1
            # At degree m, test many orbit sums. Normalization by |G| is unused.
            for _ in range(8):
                e = [0]*h
                for _ in range(m):
                    e[rng.randrange(h)] += 1
                def total(e0, s):
                    return sum(a*(moment(act(s, b), e0)-moment(act(s, c), e0))
                               for b, c, _, a in prs)
                acc = [total(e, s) for s in perms]
                assert sum(acc) == 0
                leading += any(t % p for t in acc)
                assert sum(t % p for t in acc) % p == 0
                checks += 1
                at_characteristic += m >= p
    assert leading and odd_center and at_characteristic
    print("lower moments", low_terms, "invariant tests", checks,
          "with m >= p", at_characteristic, "nontrivial before symmetrizing", leading,
          "strict half-centers", odd_center)


def controls():
    # Omitting first moments can leave a quadratic signal on short paths.
    b, c, s = (1, 0), (0, 1), (-1, -2)
    assert center_or_loop([(b, c, s)]) == (1, 1)
    assert sum(sub(b, c)) == 0
    assert b[0]**2-c[0]**2 == 1
    # Long steps can obstruct even a rational center. The two equations
    # x-(-x)=0 and x-(-x)=2M conflict, and each respects L={0} mod M.
    for m in (5, 9, 15, 35):
        assert center_or_loop([((0,), (0,), (-1,)), ((m,), (m,), (-1,))]) is None
    # Differential coefficients for the multiplicative formal group.
    # [x](t)=(1+t)^x-1 includes negative x. Its jth coefficient has
    # identically vanishing differences of order j+1, even when p <= j.
    checks = 0
    for j, x, prime in product(range(1, 19), range(-10, 10), (3, 5, 7, 13)):
        row = [binom(x+i, j) % prime for i in range(j+2)]
        for _ in range(j):
            row = [(b-a) % prime for a, b in zip(row, row[1:])]
        assert row == [1, 1]
        checks += 1
    print("formal differences", checks, "negative controls", 5)


if __name__ == "__main__":
    test_moments()
    controls()
    print("PASS")
