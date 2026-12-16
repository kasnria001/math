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
static int neg[MAX_Q], inv[MAX_Q], power[2 * MAX_Q], position[MAX_Q];
static int plus_one[MAX_Q];

// Only extension fields need the short cycle of nonzero field elements.
static int mul(int a, int b)
{
    if (degree == 1) return (a * b) % p;
    if (!a || !b) return 0;
    return power[position[a] + position[b]];
}

static int add(int a, int b)
{
    if (degree == 1) return a + b < p ? a + b : a + b - p;
    if (p == 2) return a ^ b;
    if (!a || !b) return a + b;
    // a+b = a*(1+b/a). Adding one changes only the constant coefficient.
    int ratio = power[q - 1 + position[b] - position[a]];
    return mul(a, plus_one[ratio]);
}

static int sub(int a, int b) { return add(a, neg[b]); }

static void unpack(int value, int digits[])
{
    for (int i = 0; i < degree; ++i) {
        digits[i] = value % p;
        value /= p;
    }
}

static void init_field(int size)
{
    // Monic modulus with lower terms encoded by tail, generator Z+c.
    // The bases for 25 and 27 match the paper examples.
    static const struct { int tail, c; } ext[MAX_Q + 1] = {
        [4]={3,0}, [8]={3,0}, [9]={1,1}, [16]={3,0}, [25]={2,1}, [27]={7,0},
        [32]={5,0}, [49]={1,2}, [64]={3,0}, [81]={5,0}, [121]={1,4}, [125]={6,4}
    };
    if (size < 2 || size > MAX_Q)
        fail("expected a prime power q in [2,127]");
    q = size;
    for (p = 2; p*p <= q && q % p != 0; ++p) {}
    if (p*p > q) p = q;
    if (p != q && !ext[q].tail)
        fail("q is not a prime power");
    degree = 0;
    for (int n = q; n > 1; n /= p)
        ++degree;
    unpack(ext[q].tail, modulus);
    modulus[degree] = 1;
    if (degree == 1) {
        inv[1] = 1;
        for (int i = 1; i < p; ++i) neg[i] = p - i;
        // p % i = -(p / i)*i in the field, and p % i is smaller than i.
        for (int i = 2; i < p; ++i)
            inv[i] = p - mul(p / i, inv[p % i]);
        return;
    }
    int digits[MAX_DEGREE] = {1};
    int a = 1;
    bool seen[MAX_Q] = {false};
    for (int j = 0; j < q - 1; ++j) {
        if (!a || seen[a]) fail("invalid field cycle");
        seen[a] = true;
        power[j] = power[j + q - 1] = a;
        position[a] = j;
        // Multiply by Z+c, reducing just the single overflow coefficient.
        if (p == 2) {
            a <<= 1; // c=0 for all binary extensions in this table
            if (a >= q) a ^= q + ext[q].tail;
        } else {
            int top = digits[degree - 1];
            a = 0;
            for (int i = degree - 1; i >= 0; --i) {
                int shifted = i ? digits[i - 1] : 0;
                int v = shifted + ext[q].c * digits[i] - top * modulus[i];
                digits[i] = (v + p*p) % p;
                a = p * a + digits[i];
            }
        }
    }
    if (a != 1) fail("field cycle did not close");
    for (int i = 1; i < q; ++i) {
        inv[i] = power[q - 1 - position[i]];
        neg[i] = mul(p - 1, i);
        if (p != 2) plus_one[i] = (i % p == p - 1) ? i + 1 - p : i + 1;
    }
}

// Point 0 is O. Each finite point also stores its tangent direction.
typedef struct { int x, y, dx, dy; } Point;
static Point points[MAX_POINTS];
static int count, opposite[MAX_POINTS], next[MAX_POINTS], index_of[MAX_POINTS];

static void list_points(int a1, int a2, int a3, int a4, int a6)
{
    // For y^2 + L*y = R use square roots if L=0. Otherwise y=L*z
    // reduces this to z^2+z=R/L^2, in every characteristic.
    int square[MAX_Q], shifted[MAX_Q];
    for (int i = 0; i < q; ++i) square[i] = shifted[i] = -1;
    for (int z = 0; z < q; ++z) {
        int zz = mul(z, z);
        square[zz] = shifted[add(zz, z)] = z;
    }
    count = 1;
    for (int x = 0; x < q; ++x) {
        int linear = add(mul(a1, x), a3);
        int rhs = add(mul(add(mul(add(x, a2), x), a4), x), a6);
        int y = square[rhs];
        if (linear) {
            int inverse = inv[linear];
            int z = shifted[mul(rhs, mul(inverse, inverse))];
            if (z < 0) continue;
            y = mul(linear, z);
        } else if (y < 0) continue;

        int other = sub(neg[linear], y);
        int lo = y < other ? y : other, hi = y < other ? other : y;
        int derivative = add(mul(add(mul(3 % p, x), add(a2, a2)), x), a4);
        // The tangent direction (F_y,-F_x) at lo uses F_y = lo-hi.
        int dx = sub(lo, hi);
        int dy = sub(derivative, mul(a1, lo));
        if (!dx && !dy) fail("singular curve");
        opposite[count] = count + (lo != hi);
        points[count++] = (Point){x, lo, dx, dy};
        if (lo != hi) {
            opposite[count] = count - 1;
            points[count++] = (Point){x, hi, neg[dx], sub(derivative, mul(a1, hi))};
        }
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
