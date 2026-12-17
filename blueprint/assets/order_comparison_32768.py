"""Check the m=15 case and the m=14 comparison for smaller orders."""

from contextlib import redirect_stdout
from io import StringIO

from cohomology_12288 import higman_lower, order_three_actions
from corank_four_bounds import upper_rank_nine, upper_rank_ten
from marked_kernel_bounds import s3_bound
from odd_parts_32768 import bounds as odd_bounds
from other_32768 import ROWS, other_bounds
from order_comparison_16384 import main as check_previous_order_range
from tensor_kernel_bounds import kernel_bound


def largest_order_bound():
    high_ranks = {9: upper_rank_nine(), 10: upper_rank_ten()}
    total = 0
    for d in range(1, 14):
        kernel = kernel_bound(13, d)
        kernel = min(kernel, high_ranks.get(d, kernel))
        total += kernel * (order_three_actions(d) + 2**d)
    total += sum(s3_bound(12).values())
    return total


def main():
    with redirect_stdout(StringIO()):
        check_previous_order_range()
    numerator, denominator = higman_lower(9, 6)
    assert numerator > 2**156 * denominator
    bounds = other_bounds()
    assert not set(bounds).intersection(odd_bounds)
    bounds.update(odd_bounds)
    assert 24576 not in bounds
    bounds[24576] = largest_order_bound()
    unknown = set()
    known_max = 0
    for n in range(16385, 32768):
        parts = ROWS[n - 1][:2]
        if min(parts) < 0:
            unknown.add(n)
        else:
            known_max = max(known_max, sum(parts))
    assert unknown == set(bounds) and len(bounds) == 42
    assert max(known_max, max(bounds.values())) < 2**155
    assert bounds[24576] == 34518752534790295323993442027888724716089057226
    print('The m=14 comparison for smaller orders holds')
    print('New missing table entries with exact upper bounds', len(bounds))
    print('Largest tabulated count from 16385 through 32767', known_max)
    print('Largest upper bound', max(bounds.values()))
    print('Order 32768 lower bound', (numerator + denominator - 1) // denominator)


if __name__ == '__main__':
    main()
