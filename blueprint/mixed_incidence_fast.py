"""Upper exponents for normalized maps, by integer incidence and tuple counting."""

import sys
from math import comb
from layer_count import gaussian, isotropic_spaces, form_count


def ceil64(x):
    shift = max(0, x.bit_length() - 24)
    y = -(-x // (1 << shift))
    return ((y**64) - 1).bit_length() + 64 * shift


for d in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    ambient = comb(d, 2)
    for s in range(2, min(d, 99 - d) + 1):
        h = s - 1
        grass = gaussian(d, h)
        inc = [isotropic_spaces(d, h, j) for j in range(1, d // 2 + 1)]
        levels = []
        low = 0
        for j in range(1, d // 2):
            low += form_count(d, j)
            levels.append((low, ceil64(low), max(inc[:j]), max(inc[j:])))
        for r in range(h, min(98 - d, comb(s, 2)) + 1):
            space = 2**r - 1
            raw = r * (ambient - r)
            best = raw
            for low, loglow, cover, high in levels:
                deficit = grass - space * high
                if deficit <= 0:
                    continue
                if cover <= high:
                    best = -100000
                    break
                needed = -(-deficit // (cover - high))
                if needed > min(low, space):
                    best = -100000
                    break
                logden = 0
                for k in range(1, needed.bit_length() + 1):
                    delta = needed + 1 - (1 << (k - 1))
                    if delta <= 0:
                        break
                    logden += delta.bit_length() - 1
                    candidate = (
                        2 + (k * loglow + 63) // 64 - logden + (r - k) * (ambient - r)
                    )
                    best = min(best, candidate)
            if best < raw:
                print(d, s, r, best)
    gaussian.cache_clear()
    isotropic_spaces.cache_clear()
    form_count.cache_clear()
    sys.stdout.flush()
