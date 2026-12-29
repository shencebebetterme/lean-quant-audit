/*
 * Local capture only. One U8 row, one S8 column. The untrusted JSON CLI
 * never compiles code or calls this function. No external model is loaded.
 */
#include <immintrin.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

enum { CAP = 128, BLOCK = 16 };

struct measurement {
    uint8_t packed_x[CAP];
    int8_t packed_w[CAP];
    int32_t states[CAP / BLOCK][2][4];
    int32_t merged[4];
    int32_t raw, sum_x, sum_w, cross_k, output;
};

enum mode { NORMAL, LOGICAL_COUNT, SWAPPED_WEIGHTS };

static int32_t signed_word(uint32_t u) {
    int32_t i;
    memcpy(&i, &u, sizeof i);
    return i;
}

int capture(int k, const uint8_t *x, const int8_t *w, const uint8_t *order,
            uint8_t za, int8_t zw, int mode, struct measurement *m, size_t bytes) {
    if (bytes != sizeof *m || k < 1 || k > CAP || mode < NORMAL || mode > SWAPPED_WEIGHTS)
        return 0;
    const int width = ((k + BLOCK - 1) / BLOCK) * BLOCK;
    for (int i = 0; i < k; ++i) {
        if (order[i] >= k) return 0;
        m->packed_x[i] = x[order[i]];
        m->packed_w[i] = w[order[i]];
    }
    for (int i = k; i < width; ++i) {
        m->packed_x[i] = za;
        m->packed_w[i] = zw;
    }
    if (mode == SWAPPED_WEIGHTS) {
        const int8_t tmp = m->packed_w[0];
        m->packed_w[0] = m->packed_w[1];
        m->packed_w[1] = tmp;
    }

    __m128i even = _mm_setzero_si128(), odd = _mm_setzero_si128();
    for (int i = 0; i < width; i += BLOCK) {
        const int block = i / BLOCK;
        const __m128i a = _mm_loadu_si128((const __m128i *)(m->packed_x + i));
        const __m128i b = _mm_loadu_si128((const __m128i *)(m->packed_w + i));
        if (block & 1)
            odd = _mm_dpbusd_epi32(odd, a, b);
        else
            even = _mm_dpbusd_epi32(even, a, b);
        _mm_storeu_si128((__m128i *)m->states[block][0], even);
        _mm_storeu_si128((__m128i *)m->states[block][1], odd);
    }
    _mm_storeu_si128((__m128i *)m->merged, _mm_add_epi32(even, odd));

    uint32_t acc = 0;
    for (int i = 0; i < 4; ++i) acc += (uint32_t)m->merged[i];
    m->raw = signed_word(acc);
    // Both byte sums fit even a signed 16-bit word at this capture cap.
    m->sum_x = m->sum_w = 0;
    for (int i = 0; i < width; ++i) {
        m->sum_x += m->packed_x[i];
        m->sum_w += m->packed_w[i];
    }
    m->cross_k = mode == LOGICAL_COUNT ? k : width;
    acc -= (uint32_t)za * (uint32_t)m->sum_w;
    acc -= (uint32_t)zw * (uint32_t)m->sum_x;
    acc += (uint32_t)m->cross_k * (uint32_t)za * (uint32_t)zw;
    m->output = signed_word(acc);
    return 1;
}
