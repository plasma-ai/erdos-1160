"""Bound neither-normal groups whose order-three action fixes the Frattini subgroup."""

from functools import cache
from math import log2
from pathlib import Path

from cohomology_12288 import higman_lower
from elementary_central_burnside import gaussian


@cache
def rank_table():
    path = Path(__file__).with_name('s3_ordinary_rank_bounds_19_45.tsv')
    rows = {}
    for line in path.read_text().splitlines():
        n, d, quarter_bits, *_ = map(int, line.split())
        key = n, d
        if key in rows:
            raise AssertionError('Duplicate rank bound')
        rows[key] = quarter_bits
    return rows


@cache
def marked_groups(exponent):
    if exponent < 19:
        return (exponent+1)*2**((exponent**3+7)//8+exponent)
    return sum(
        (2**rank-1) * 2**((rank_table()[exponent, rank]+3)//4)
        for rank in range(1, exponent+1)
    )


def fixed_frattini_bound(m):
    n = m-3
    return sum(
        marked_groups(n-2*a+1) * sum(
            gaussian(a*a, width, 2)*2**((n+1)*width)
            for width in range(min(a*a, n-2*a)+1)
        )
        for a in range(1, n//2+1)
    )


if __name__ == '__main__':
    for m in range(31, 49):
        d = (2*m-1)//3
        numerator, denominator = higman_lower(d, m-d)
        count = fixed_frattini_bound(m)
        allowance = 8 if m == 31 else 32
        if 2**allowance * count * denominator >= numerator:
            raise AssertionError(f'The fixed-Frattini case exceeded its allowance at m={m}')
        print(m, log2(numerator)-log2(count*denominator))
