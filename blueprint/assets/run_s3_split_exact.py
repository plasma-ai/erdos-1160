"""Compute the exact split recurrence from the profiles and multiplier ceilings."""

import argparse
from math import log2
from pathlib import Path
from subprocess import PIPE, Popen

from cohomology_12288 import higman_lower
import s3_early_bridge as bridge
from s3_fixed_frattini_m30 import fixed_frattini_bound


def profile_rows(rank, maximum):
    lines = [f'{rank} {maximum}']
    for slack in range(maximum - rank + 1):
        for derived in range(maximum - rank - slack + 1):
            n = rank + slack + derived
            profiles = bridge.whole.profiles(n, rank, derived)
            lines.append(str(len(profiles)))
            for group_class, first in profiles:
                exponent = bridge.extension_exponent(n, rank, derived, group_class, first)
                lines.append(f'{group_class} {first} {exponent}')
    return '\n'.join(lines) + '\n'


def rank_count_rows(start, stop, ranks, binary, *, derived=False, peak=False, collapse=False,
           rank_stops=None):
    lower, upper = start-3, stop-3
    command = [str(binary)]
    if derived:
        command.append('--derived')
    if peak:
        command.append('--peak')
    if collapse:
        command.append('--collapse-reflections')
    with Popen(command, stdin=PIPE, stdout=PIPE, text=True) as process:
        process.stdin.write(f'{lower} {upper}\n')
        for rank in ranks:
            rank_stop = rank_stops[rank] if rank_stops is not None else stop
            process.stdin.write(profile_rows(rank, rank_stop-3))
            process.stdin.flush()
            for m in range(max(start, rank+3), rank_stop+1):
                line = process.stdout.readline().split()
                if len(line) != 3:
                    raise RuntimeError('The C++ recurrence ended inside a rank block')
                actual_m, actual_rank, count = map(int, line)
                if (actual_m, actual_rank) != (m, rank) or count < 0:
                    raise RuntimeError('The C++ recurrence returned an invalid rank row')
                yield m, rank, count
        process.stdin.close()
        if process.wait() != 0 or process.stdout.read():
            raise RuntimeError('The C++ recurrence did not end at the last rank')


def comparison(start, stop, ranks, binary, *, show_exact=False, verify=False, derived=False,
               peak=False, collapse=False, screen_bits=None, report=True):
    if derived:
        from s3_fixed_derived_m30 import fixed_derived_bound

        fixed_bound = fixed_derived_bound
    else:
        fixed_bound = fixed_frattini_bound
    totals = dict.fromkeys(range(start, stop+1), 0)
    screened = {}
    if screen_bits is not None:
        from s3_moving_kernel_weights_m30 import rank_upper

        for m in totals:
            balanced = (2*m-1)//3
            numerator, denominator = higman_lower(balanced, m-balanced)
            for rank in range(ranks.start, min(ranks.stop, m-2)):
                cheap = rank_upper(m, rank)
                if 2**screen_bits*cheap*denominator < numerator:
                    screened[m, rank] = cheap
    rank_stops = {}
    for rank in ranks:
        needed = (m for m in range(max(start, rank+3), stop+1) if (m, rank) not in screened)
        last = max(needed, default=0)
        if last:
            rank_stops[rank] = last
    observed = {}
    for m, rank, count in rank_count_rows(start, stop, rank_stops, binary, derived=derived, peak=peak,
                                  collapse=collapse, rank_stops=rank_stops):
        count = min(count, screened.pop((m, rank), count))
        totals[m] += count
        if verify:
            observed[m, rank] = count
        if report and show_exact:
            print('rank', m, rank, count, flush=True)
        elif report:
            exponent = f'{log2(count):.9f}' if count else '-inf'
            print('rank', m, rank, exponent, flush=True)
    for (m, rank), cheap in screened.items():
        totals[m] += cheap
        if report:
            exponent = f'{log2(cheap):.9f}' if cheap else '-inf'
            print('screened', m, rank, cheap if show_exact else exponent, flush=True)
    if verify:
        from s3_moving_frattini_m30 import rank_range

        expected = rank_range(range(start-3, stop-2), ranks)
        for (m, rank), count in observed.items():
            if count != expected[m-3][rank]:
                raise AssertionError(f'C++ and Python counts differ at m={m}, d={rank}')
        if report:
            print('C++ and Python counts agree', flush=True)
    return {m: count + fixed_bound(m) for m, count in totals.items()}


def neither_normal_bounds(start, stop, binary):
    """Return all-rank integer upper counts at each comparison exponent."""
    if not 38 <= start <= stop <= 48:
        raise ValueError('The split comparison covers exponents 38 through 48')
    return comparison(start, stop, range(2, stop-2), Path(binary).resolve(),
                      derived=True, collapse=True, screen_bits=14, report=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('start', type=int)
    parser.add_argument('stop', type=int)
    parser.add_argument('--low-rank', type=int, default=2)
    parser.add_argument('--high-rank', type=int)
    parser.add_argument('--binary', type=Path, default=Path(__file__).with_name('s3_split_exact'))
    parser.add_argument('--exact', action='store_true')
    parser.add_argument('--derived', action='store_true')
    parser.add_argument('--peak', action='store_true')
    parser.add_argument('--collapse-reflections', action='store_true')
    parser.add_argument('--screen-bits', type=int)
    parser.add_argument('--verify-python', action='store_true')
    parser.add_argument('--minimum-deficit', type=int)
    args = parser.parse_args()
    maximum_rank = args.high_rank if args.high_rank is not None else args.stop-3
    ranks = range(args.low_rank, maximum_rank+1)
    full = args.low_rank == 2 and maximum_rank == args.stop-3
    if not (31 <= args.start <= args.stop <= 48 and 2 <= args.low_rank <= maximum_rank <= args.stop-3):
        parser.error('Orders must lie in 31..48 and ranks in 2..stop-3')
    if args.minimum_deficit is not None and (not full or args.minimum_deficit < 0):
        parser.error('An integer deficit check requires all ranks and a nonnegative deficit')
    if args.verify_python and (args.derived or args.collapse_reflections):
        parser.error('Direct Python verification requires the Frattini split with all reflections')
    if args.screen_bits is not None and (not args.derived or args.screen_bits < 0):
        parser.error('The rank screen requires the derived split and a nonnegative deficit')
    totals = comparison(args.start, args.stop, ranks, args.binary.resolve(),
                        show_exact=args.exact, verify=args.verify_python,
                        derived=args.derived, peak=args.peak, collapse=args.collapse_reflections,
                        screen_bits=args.screen_bits)
    for m, count in totals.items():
        d = (2*m-1)//3
        numerator, denominator = higman_lower(d, m-d)
        deficit = log2(numerator) - log2(count*denominator)
        print('full' if full else 'partial', m, f'{log2(count):.9f}', f'{deficit:.9f}', flush=True)
        if args.minimum_deficit is not None and 2**args.minimum_deficit*count*denominator >= numerator:
            raise AssertionError(f'The count exceeded the budget at m={m}')


if __name__ == '__main__':
    main()
