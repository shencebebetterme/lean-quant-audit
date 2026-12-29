/* Local differential test compiled with undefined-behavior and bounds traps. */
#include "../scripts/vnni_kernel.c"
#include <assert.h>
#include <stdio.h>

int main(void) {
    uint8_t x[CAP], order[CAP];
    int8_t w[CAP];
    struct measurement m;
    int trials = 0;
    for (int k = 1; k <= CAP; ++k) {
        for (int i = 0; i < k; ++i) {
            x[i] = (uint8_t)(255 - (i * 101) % 256);
            w[i] = (int8_t)((i * 57) % 256 - 128);
            order[i] = (uint8_t)(k - i - 1);
        }
        const int padded = ((k + 15) / 16) * 16;
        // The 16 by 16 grid includes all four pairs of endpoint zero points.
        for (int za = 0; za <= 255; za += 17) {
            for (int zw = -128; zw <= 127; zw += 17) {
                int32_t exact = 0;
                for (int i = 0; i < k; ++i)
                    exact += (x[i] - za) * (w[i] - zw);
                for (int mode = NORMAL; mode <= LOGICAL_COUNT; ++mode) {
                    assert(capture(k, x, w, order, za, zw, mode, &m, sizeof m));
                    const int drift = mode == LOGICAL_COUNT ? (k - padded) * za * zw : 0;
                    assert(m.output == exact + drift);
                    ++trials;
                }
            }
        }
    }
    assert(!capture(0, x, w, order, 0, 0, NORMAL, &m, sizeof m));
    assert(!capture(CAP + 1, x, w, order, 0, 0, NORMAL, &m, sizeof m));
    assert(!capture(CAP, x, w, order, 0, 0, NORMAL, &m, sizeof m - 1));
    order[0] = CAP;
    assert(!capture(CAP, x, w, order, 0, 0, NORMAL, &m, sizeof m));
    printf("%d\n", trials);
    return 0;
}
