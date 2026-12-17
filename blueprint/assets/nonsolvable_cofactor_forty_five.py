"""Check the nonsolvable odd-part 45 comparison."""

import argparse
from fractions import Fraction as F
from functools import cache
from math import prod
from pathlib import Path

from nonsolvable_cofactor_twenty_one import higman, kernel_exponent
from nonsolvable_cofactor_twenty_one_small import (
    PRECISION, gaussian, gl, higman_floor, involution_weight,
    relative_weight, scaled_ceiling, sylow_order,
)
from nonsolvable_rank_input import read_ranks


FIRST_TABLE_COMPARISON = 53
FIRST_TAIL_KERNEL = 265
ENVELOPES = {
    8: (1, F(1, 2), F(49, 10), 3, 0),
    9: (4, F(7, 6), F(69, 10), 7, 1),
    10: (4, F(27, 20), F(37, 4), 12, 1),
    11: (1, F(3, 2), F(6), 3, 0),
}


def table_comparison(path):
    kernels = {}
    for row in path.read_text().splitlines():
        fields = row.split()
        if len(fields) == 7:
            n, quarter_bits = map(int, fields[:2])
            kernels[n] = F(quarter_bits, 4)
    assert set(range(19, FIRST_TAIL_KERNEL)) <= kernels.keys()
    minimum_gap = None
    for m in range(FIRST_TABLE_COMPARISON, FIRST_TAIL_KERNEL + 11):
        terms = [F(0)] * 10
        for b, (count, quadratic, linear, extra, log_factor) in ENVELOPES.items():
            for n in range(1, min(m - b, FIRST_TAIL_KERNEL - 1) + 1):
                exponent = (kernel_exponent(n, kernels) + quadratic * n**2
                            + linear * n + extra + log_factor * (n + 1).bit_length())
                terms.extend([exponent] * count)
        gap = higman(m) - max(terms) - len(terms).bit_length()
        assert gap > 12, (m, gap)
        if minimum_gap is None or gap < minimum_gap[0]:
            minimum_gap = (gap, m)
    print(f'Finite table minimum gap {minimum_gap[0]} at m={minimum_gap[1]}')


@cache
def involutions(d):
    return sum(gaussian(d, k) * prod(2**(d-k) - 2**i for i in range(k))
               for k in range(d // 2 + 1))


@cache
def order_three(d):
    total = 0
    for j in range(d // 2 + 1):
        f = d - 2 * j
        gl4 = prod(4**j - 4**i for i in range(j))
        total += gl(d) // (gl(f) * gl4)
    return total


@cache
def inversion_pairs(d):
    total = 0
    for j in range(d // 2 + 1):
        f = d - 2 * j
        gl4 = prod(4**j - 4**i for i in range(j))
        total += (gl(d) // (gl(f) * gl4)) * (gl4 // gl(j)) * involutions(f)
    return total


@cache
def extension_weights(n, d):
    lift = d * (n - d)
    inv = involution_weight(d)
    three = sylow_order(d, 3)
    five = sylow_order(d, 5)
    return (
        (8, 1, inv * three**2 << (lift + 3 * n - d)),
        (9, 1, inv * three**2 << (lift + 5 * n - d)),
        (9, 1, inv * five << (lift + 3 * n - d)),
        (9, 2, inv * five * order_three(d) << (2 * lift + 5 * n - d)),
        (10, 1, inv * five * inversion_pairs(d) << (3 * lift + 9 * n - d)),
        (10, 1, inv * five << (lift + 4 * n - d)),
        (10, 1, inv * three << (lift + 4 * n - d)),
        (10, 1, three * gl(d) << (lift + 3 * n)),
        (11, 1, inv * gl(d) << (2 * lift + 6 * n - d)),
    )


def small_comparison():
    ranks = read_ranks(FIRST_TABLE_COMPARISON - 9)
    worst = (0, 0)
    for m in range(8, FIRST_TABLE_COMPARISON):
        lower = 2**higman_floor(m)
        total = scaled_ceiling(10, lower)
        for n in range(1, m - 7):
            for d in range(1, n + 1):
                for b, count, weight in extension_weights(n, d):
                    if n + b > m:
                        continue
                    absolute = scaled_ceiling(weight << ranks[n, d], lower)
                    relative = relative_weight(n, d, b, weight)
                    total += count * (min(absolute, relative) if relative is not None else absolute)
        assert total < 2**(PRECISION - 10), (m, total)
        worst = max(worst, (total, m))
    ratio = F(worst[0], 2**PRECISION)
    print(f'Maximum ratio bound for m=8..52 is {ratio} at m={worst[1]}')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--ranks', action='store_true')
    parser.add_argument('--kernel-table', type=Path,
                        default=Path(__file__).with_name('unweighted_finite_kernels.tsv'))
    args = parser.parse_args()
    if args.ranks:
        small_comparison()
    else:
        table_comparison(args.kernel_table)


if __name__ == '__main__':
    main()
