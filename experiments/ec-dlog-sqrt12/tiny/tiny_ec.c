// Finite geometry exercise. Every field element and every curve point fits
// in a classroom-sized table. See README.md for the field encodings.
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { MAX_Q = 127, MAX_DEGREE = 6, MAX_POINTS = 2 * MAX_Q + 1 };

static void fail(const char *reason)
{
    fprintf(stderr, "tiny_ec: %s\n", reason);
    exit(2);
}

// An element is the base-p encoding of a polynomial, constant term first.
static int q, p, degree, modulus[MAX_DEGREE + 1];
static unsigned char sum[MAX_Q][MAX_Q], product[MAX_Q][MAX_Q];
static int neg[MAX_Q], inv[MAX_Q];

static int add(int a, int b) { return sum[a][b]; }
static int sub(int a, int b) { return sum[a][neg[b]]; }
static int mul(int a, int b) { return product[a][b]; }

static void unpack(int value, int digits[])
{
    for (int i = 0; i < degree; ++i) {
        digits[i] = value % p;
        value /= p;
    }
}

static int init_product(const int a[], const int b[])
{
    int c[2 * MAX_DEGREE] = {0};
    for (int i = 0; i < degree; ++i)
        for (int j = 0; j < degree; ++j)
            c[i + j] += a[i] * b[j];
    for (int k = 2 * degree - 2; k >= degree; --k)
        for (int j = 0; j < degree; ++j)
            c[k - degree + j] -= (c[k] % p) * modulus[j];
    int code = 0;
    for (int k = degree - 1; k >= 0; --k)
        code = p * code + (c[k] % p + p) % p;
    return code;
}

static void init_field(int size)
{
    // Lower coefficients of a monic irreducible polynomial, encoded in
    // base p. The choices for 25 and 27 match ec-dlog-lean/check_examples.py.
    static const int lower[MAX_Q + 1] = {
        [4]=3, [8]=3, [9]=1, [16]=3, [25]=2, [27]=7, [32]=5,
        [49]=1, [64]=3, [81]=5, [121]=1, [125]=6
    };
    if (size < 2 || size > MAX_Q)
        fail("expected a prime power q in [2,127]");
    q = size;
    for (p = 2; q % p != 0; ++p) {}
    if (p != q && !lower[q])
        fail("q is not a prime power");
    degree = 0;
    for (int n = q; n > 1; n /= p)
        ++degree;
    unpack(lower[q], modulus);
    modulus[degree] = 1;
    int digits[MAX_Q][MAX_DEGREE];
    for (int a = 0; a < q; ++a)
        unpack(a, digits[a]);
    // Both tables are symmetric, and all entries fit in one byte.
    for (int a = 0; a < q; ++a) {
        for (int b = 0; b <= a; ++b) {
            int s, t;
            if (degree == 1) {
                s = (a + b) % p;
                t = (a * b) % p;
            } else {
                s = 0;
                for (int j = degree - 1; j >= 0; --j)
                    s = p * s + (digits[a][j] + digits[b][j]) % p;
                t = init_product(digits[a], digits[b]);
            }
            sum[a][b] = sum[b][a] = (unsigned char)s;
            product[a][b] = product[b][a] = (unsigned char)t;
            if (s == 0) {
                neg[a] = b;
                neg[b] = a;
            }
            if (t == 1) {
                inv[a] = b;
                inv[b] = a;
            }
        }
    }
    for (int a = 1; a < q; ++a)
        if (!inv[a]) fail("invalid field table");
}

// Point 0 is O. Each finite point also stores its tangent direction.
typedef struct { int x, y, dx, dy; } Point;
static Point points[MAX_POINTS];
static int count, opposite[MAX_POINTS], next[MAX_POINTS], index_of[MAX_POINTS];

static void list_points(int a1, int a2, int a3, int a4, int a6)
{
    count = 1;
    for (int x = 0; x < q; ++x) {
        int start = count;
        int linear = add(mul(a1, x), a3);
        int rhs = add(mul(add(mul(add(x, a2), x), a4), x), a6);
        int derivative = add(mul(add(mul(3 % p, x), add(a2, a2)), x), a4);
        for (int y = 0; y < q; ++y) {
            if (mul(y, add(y, linear)) != rhs) continue;
            // For F(x,y) = 0 use the direction (F_y, -F_x).
            int dx = add(add(y, y), linear);
            int dy = sub(derivative, mul(a1, y));
            if (!dx && !dy) fail("singular curve");
            if (count - start == 2) fail("more than two roots at one x");
            points[count++] = (Point){x, y, dx, dy};
        }
        // Reflection exchanges the two roots at this x, or fixes a double root.
        for (int i = start; i < count; ++i)
            opposite[i] = start + count - 1 - i;
    }
}

// Construct the entire permutation R -> P + R from lines through P.
// After removing one copy of P each nonvertical line has two residual
// intersections. A lone rational intersection must be a double root.
static void translation(int base)
{
    next[0] = base;
    if (!base) {
        for (int i = 1; i < count; ++i) next[i] = i;
        return;
    }
    int first[MAX_Q] = {0};
    Point b = points[base];
    for (int i = 1; i < count; ++i) {
        Point r = points[i];
        int dx = i == base ? b.dx : sub(r.x, b.x);
        int dy = i == base ? b.dy : sub(r.y, b.y);
        if (!dx) {
            next[i] = 0; // vertical line: R = -P
            continue;
        }
        int slope = mul(dy, inv[dx]);
        int j = first[slope];
        if (!j) {
            first[slope] = i;
            next[i] = opposite[i]; // double root unless a partner follows
        } else {
            next[i] = opposite[j];
            next[j] = opposite[i];
        }
    }
}

static int label_cycle(void)
{
    bool seen[MAX_POINTS] = {false};
    for (int i = 0; i < count; ++i) {
        if (seen[next[i]]) fail("translation is not a permutation");
        seen[next[i]] = true;
        index_of[i] = -1;
    }
    int r = 0, cur = 0;
    do {
        index_of[cur] = r++;
        cur = next[cur];
    } while (cur != 0);
    if (count % r) fail("period does not divide curve size");
    return r;
}

static int number(const char **s, int limit)
{
    const char *start = *s;
    int n = 0;
    while (**s >= '0' && **s <= '9') {
        n = 10 * n + (**s - '0');
        if (n >= limit) fail("number out of range");
        ++*s;
    }
    if (*s == start) fail("expected a nonnegative decimal integer");
    return n;
}

static int integer(const char *s, int limit)
{
    int n = number(&s, limit);
    if (*s) fail("invalid number");
    return n;
}

static int point_id(const char *s)
{
    if (strcmp(s, "O") == 0) return 0;
    int x = number(&s, q);
    if (*s != ',') fail("expected x,y or O");
    ++s;
    int y = integer(s, q);
    for (int i = 1; i < count; ++i)
        if (points[i].x == x && points[i].y == y) return i;
    fail("point is not on the curve");
    return -1;
}

static void print_point(int i)
{
    if (!i) printf("O");
    else printf("%d,%d", points[i].x, points[i].y);
}

static void print_row(int i)
{
    printf("Q=");
    print_point(i);
    if (index_of[i] < 0) printf(" i=none");
    else printf(" i=%d", index_of[i]);
    printf(" P+Q=");
    print_point(next[i]);
    putchar('\n');
}

static const char usage[] =
    "Usage: tiny_ec q [a1 a2 a3] a4 a6 P Q\n"
    "  y^2 + a1*x*y + a3*y = x^3 + a2*x^2 + a4*x + a6\n"
    "  q: prime power 2..127. Field codes 0..q-1 (base-p digits).\n"
    "  P,Q: x,y or O. Use all for Q to display the complete table.\n"
    "  Example: tiny_ec 17 2 2 5,1 0,6\n";

int main(int argc, char **argv)
{
    if (argc == 2 && strcmp(argv[1], "--help") == 0) {
        fputs(usage, stdout);
        return 0;
    }
    if (argc != 6 && argc != 9) {
        fputs(usage, stderr);
        return 2;
    }
    init_field(integer(argv[1], MAX_Q + 1));
    int a[5] = {0};
    int first = argc == 6 ? 3 : 0; // short form supplies only a4, a6
    for (int i = first; i < 5; ++i)
        a[i] = integer(argv[2 + i - first], q);
    list_points(a[0], a[1], a[2], a[3], a[4]);
    int base = point_id(argv[argc - 2]);
    const char *target = argv[argc - 1];
    bool all = strcmp(target, "all") == 0;
    int id = all ? 0 : point_id(target);
    translation(base);
    int order = label_cycle();
    printf("q=%d p=%d modulus=", q, p);
    for (int j = 0; j <= degree; ++j)
        printf("%s%d", j ? "," : "", modulus[j]);
    printf(" points=%d ordP=%d\n", count, order);
    if (all)
        for (int i = 0; i < count; ++i) print_row(i);
    else print_row(id);
    return 0;
}
