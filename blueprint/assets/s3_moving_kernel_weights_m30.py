"""Bound moving-derived groups by the exact rank table and a fixed-kernel weight."""

from functools import cache

from cohomology_12288 import gaussian, gl
from s3_fixed_frattini_m30 import rank_table
from s3_sylow_cycle_weights import moving_counts


@cache
def action_weight(d, w):
    if w < 2:
        return 0
    total = 0
    for a, multiplicity in enumerate(moving_counts(d)[1:], 1):
        f = d-2*a
        reflection_lifts = sum(
            gaussian(f, j)*gaussian(f-j, j)*gl(j)
            * 2**((f+a+1)*w + f-j-2*(f+1))
            for j in range(f//2+1)
        )
        total += multiplicity * (gl(a, 4)//gl(a)) * reflection_lifts
    return total


def rank_upper(m, d):
    n = m-3
    return action_weight(d, n-d) * 2**((rank_table()[n, d]+3)//4)
