"""Check the cumulative group-count comparisons at m=7 through m=17."""

from contextlib import redirect_stdout
from io import StringIO
from math import comb

from cohomology_12288 import higman_lower
from corank_five_bounds import bounds as corank_five
from fitting_65536 import kernels
from high_rank_32768 import bounds as high_rank_32768
from main_order_49152 import low_rank_bound, upper_rank_eight
from radical_tensor_32768 import rank_bound as rank_with_radical
from rank_seven_16384 import bound as rank_seven_16384
from rank_seven_32768 import bound as rank_seven_32768
from order_comparison_65536 import main_order_bound
from tensor_kernel_bounds import kernel_bound
from upper_half_65536 import new_order_bound, old_order_bound, order_57344_bound

with redirect_stdout(StringIO()):
    from finite_group_counts import bound_3072, rows


def disjoint_family_limit(dimension, width):
    total, orbit = higman_lower(dimension, width)
    omitted = (2**dimension - 1) * 2**(width * (comb(dimension + 1, 2) - dimension))
    assert total > omitted
    return total - omitted, orbit


def earlier_nonpowers(m):
    return sum(
        bound_3072 if order == 3072 else old_order_bound(order)
        for order in range(1, 2**m)
        if order.bit_count() != 1
    )


def middle_rank_totals():
    ranks_at_16384 = corank_five()
    ranks_at_16384.update({7: rank_seven_16384(), 8: upper_rank_eight()})
    ranks_at_16384.update({d: low_rank_bound(14, d) for d in range(2, 7)})
    ranks_at_32768 = high_rank_32768()
    ranks_at_32768.update({6: rank_with_radical(15, 6), 7: rank_seven_32768()})
    ranks_at_32768.update({d: low_rank_bound(15, d) for d in range(2, 6)})
    return tuple(
        sum(
            bounds[d] if d in bounds else kernel_bound(exponent, d)
            for d in range(1, exponent + 1)
        )
        for exponent, bounds in ((14, ranks_at_16384), (15, ranks_at_32768))
    )


def upper_half_131072():
    from nonsolvable_131072 import nonsolvable_bound
    from order_81920 import bound as bound_81920
    from order_98304 import bound as bound_98304
    from order_118098 import bound as bound_118098
    from screen_131072 import solvable_bound

    dedicated = {81920: bound_81920(), 98304: bound_98304(), 118098: bound_118098()}
    return sum(
        (dedicated[order] if order in dedicated else solvable_bound(order))
        + nonsolvable_bound(order)
        for order in range(65537, 131072)
    )


def verify(m, dimension, width, nonpowers, older_power):
    # The largest prior power is supplied separately by direct-product injection.
    upper = nonpowers + (m - 1) * older_power
    numerator, denominator = disjoint_family_limit(dimension, width)
    assert upper * denominator < numerator
    lower = (numerator + denominator - 1) // denominator
    print(m, 'excluded-largest upper', upper, 'disjoint-family lower', lower, flush=True)


def main():
    counts = [row[0] + row[1] for row in rows[:2047]]
    assert all(min(row[:2]) >= 0 for row in rows[:2047])
    for m in range(7, 11):
        upper = sum(counts[:2**m - 1])
        lower = counts[2**m - 1]
        assert upper < lower
        print(m, 'exact sum', upper, 'exact power count', lower, flush=True)
    numerator, denominator = higman_lower(7, 4)
    assert sum(counts) * denominator < numerator
    print(11, 'exact sum', sum(counts), 'power-of-two lower',
          (numerator + denominator - 1) // denominator, flush=True)

    for m, dimension, width in ((12, 7, 5), (13, 8, 5), (14, 9, 5), (15, 9, 6)):
        exponent = m - 2
        older_power = (
            old_order_bound(1024) if exponent == 10
            else sum(kernels(exponent, d) for d in range(1, exponent + 1))
        )
        verify(m, dimension, width, earlier_nonpowers(m), older_power)

    g16384, g32768 = middle_rank_totals()
    dedicated = {49152: main_order_bound(), 57344: order_57344_bound()}
    upper_half_65536 = sum(new_order_bound(order, dedicated) for order in range(32769, 65536))
    through_65535 = earlier_nonpowers(15) + upper_half_65536
    verify(16, 10, 6, through_65535, g16384)
    verify(17, 11, 6, through_65535 + upper_half_131072(), g32768)


if __name__ == '__main__':
    main()
