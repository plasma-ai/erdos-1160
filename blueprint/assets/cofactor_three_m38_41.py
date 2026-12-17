"""Check the odd-part-three comparison at exponents 38 through 41."""

from argparse import ArgumentParser
from contextlib import redirect_stdout
from io import StringIO
from math import log2
from pathlib import Path
from shlex import split
from subprocess import check_output, run
from tempfile import TemporaryDirectory

import normal_low_ranks_30_to_52 as low
import normal_middle_ranks_30_to_52 as middle
import normal_rank_thirteen_m30 as next_ranks
from normal_large_ranks_m34_52 import bounds as large_normal_bounds
from normal_ranks_twelve_thirteen_uniform import central_quotient_cost
from ranks_seven_eight_1048576 import higman_parameters
from run_s3_split_exact import comparison


def intermediate_bounds(first, last):
    result = {}
    for m in range(first, min(last, 39) + 1):
        result[m] = sum(next_ranks.bound(rank, m - 2) for rank in (12, 13))
    if last >= 40:
        ranks = {rank: next_ranks.bound(rank, 37) for rank in (12, 13)}
        for m in range(40, last + 1):
            ranks = {rank: value * 2**central_quotient_cost(rank, m - 3)
                     for rank, value in ranks.items()}
            if m >= first:
                result[m] = sum(ranks.values())
    return result


def neither_normal_bounds(first, last):
    source = Path(__file__).with_name('s3_split_exact.cpp')
    flags = []
    for flag in split(check_output(['pkg-config', '--cflags', '--libs', 'gmpxx'], text=True)):
        if flag.startswith('-I'):
            flags.extend(('-isystem', flag[2:]))
        else:
            flags.append(flag)
    with TemporaryDirectory() as directory:
        binary = Path(directory) / 's3_split_exact'
        run(['c++', '-std=c++17', '-O3', '-Werror', str(source), *flags, '-o', str(binary)], check=True)
        with redirect_stdout(StringIO()):
            return comparison(first, last, range(2, last - 2), binary,
                              derived=True, collapse=True, screen_bits=14)


def bounds(first, last):
    high = large_normal_bounds(first, last)
    intermediate = intermediate_bounds(first, last)
    neither = neither_normal_bounds(first, last)
    return {
        m: low.bound(m) + middle.bound(m) + intermediate[m] + high[m] + neither[m]
        for m in range(first, last + 1)
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('first', nargs='?', type=int, default=38)
    parser.add_argument('last', nargs='?', type=int, default=41)
    args = parser.parse_args()
    if not 38 <= args.first <= args.last <= 41:
        parser.error('The comparison exponents must lie from 38 through 41')
    for m, total in bounds(args.first, args.last).items():
        numerator, denominator = higman_parameters(m)
        if 32 * total * denominator >= numerator:
            raise AssertionError(f'The odd-part-three subtotal exceeded its allowance at m={m}')
        print(m, log2(total), total * denominator / numerator, flush=True)


if __name__ == '__main__':
    main()
