"""Check the high-rank normal-Sylow subtotals for exponents 34 through 52."""

from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

from cohomology_12288 import higman_lower, order_three_actions
from cumulative_131072 import disjoint_family_limit


def rank_terms(first, last):
    """Return weighted normal-Sylow bounds by exponent and rank."""
    source = Path(__file__).with_name('ordinary_depth_fixed_multiplicity.cpp')
    with TemporaryDirectory() as directory:
        binary = Path(directory) / 'rank_bounds'
        run(['c++', '-std=c++17', '-O3', '-Werror', str(source), '-o', str(binary)], check=True)
        rows = check_output([str(binary), str(first - 2), str(last - 2)], text=True)
    ranks = {m: {} for m in range(first, last + 1)}
    for line in rows.splitlines():
        n, d, quarter_bits, *_ = map(int, line.split())
        if d >= 14:
            ranks[n + 2][d] = 2**((quarter_bits + 3) // 4) * (2**d + order_three_actions(d))
    return ranks


def bounds(first, last):
    """Sum ranks from fifteen at m=34 and from fourteen otherwise."""
    ranks = rank_terms(first, last)
    return {
        m: sum(ranks[m][d] for d in range(15 if m == 34 else 14, m - 1))
        for m in range(first, last + 1)
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('first', type=int, nargs='?', default=34)
    parser.add_argument('last', type=int, nargs='?', default=52)
    args = parser.parse_args()
    if not 34 <= args.first <= args.last <= 52:
        parser.error('The exponent range must lie within 34 through 52')

    for m, upper in bounds(args.first, args.last).items():
        _, rank = max((Fraction(*higman_lower(d, m - d)), d) for d in range(1, m))
        numerator, denominator = disjoint_family_limit(rank, m - rank)
        minimum = {34: 14, 35: 5, 36: 27}.get(m, 41)
        if ((upper * denominator) << minimum) >= numerator:
            raise AssertionError(f'Normal-Sylow subtotal exceeds disjoint allowance at m={m}')
        certified_bits = (numerator // (denominator * upper)).bit_length() - 1
        print(f'm={m}, certified normal-Sylow margin {certified_bits} bits')


if __name__ == '__main__':
    main()
