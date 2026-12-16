// In-process timing of the fixed classroom examples, including table setup.
// Override TINY_SOURCE at compile time to compare a previous version.
#include <time.h>

#ifndef TINY_SOURCE
#define TINY_SOURCE "tiny_ec.c"
#endif
#define main tiny_cli_main
#include TINY_SOURCE
#undef main

typedef struct {
    int size, a1, a2, a3, a4, a6;
    const char *base, *target;
    int order, index;
} Example;

static const Example examples[] = {
    { 17,  0,  0,  0, 2, 2, "5,1",  "0,6",     19,  7},
    { 25,  0,  0,  0, 2, 5, "1,14", "4,22",    25, 18},
    { 47, 44, 33, 28, 0, 0, "0,0",  "26,43",   53, 17},
    { 64,  1,  0,  0, 0, 1, "6,35", "1,0",     28,  7},
    {125,  0,  0,  0, 1, 0, "5,2",  "109,65",  37,  7},
    {127,  0,  0,  0, 2, 3, "2,53", "3,6",    106, 96}
};

static double batch(const Example *e, int repetitions)
{
    clock_t start = clock();
    for (int i = 0; i < repetitions; ++i) {
        init_field(e->size);
        list_points(e->a1, e->a2, e->a3, e->a4, e->a6);
        int base = point_id(e->base), target = point_id(e->target);
        translation(base);
        if (label_cycle() != e->order || index_of[target] != e->index)
            fail("incorrect benchmark result");
    }
    clock_t end = clock();
    if (start == (clock_t)-1 || end == (clock_t)-1 || end < start)
        fail("CPU clock unavailable");
    return (double)(end - start) / CLOCKS_PER_SEC;
}

static int compare_times(const void *a, const void *b)
{
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

int main(void)
{
    enum { SAMPLES = 9 };
    puts("q,repetitions_per_sample,median_cpu_us");
    for (size_t i = 0; i < sizeof examples / sizeof examples[0]; ++i) {
        const Example *e = &examples[i];
        int reps = 32;
        while (batch(e, reps) < 0.01) {
            if (reps >= 1 << 22) fail("CPU clock resolution too low");
            reps *= 2;
        }
        double times[SAMPLES];
        for (int j = 0; j < SAMPLES; ++j)
            times[j] = batch(e, reps) * 1e6 / reps;
        qsort(times, SAMPLES, sizeof *times, compare_times);
        printf("%d,%d,%.3f\n", e->size, reps, times[SAMPLES / 2]);
    }
    return 0;
}
