"""Verify the new orders for the m=16 group-count comparison."""

from cohomology_12288 import higman_lower
from fitting_65536 import bound as fitting_bound, minimal_normal_bound
from main_order_49152 import normal_sylow_bound, rank_ten_s3, s3_bound, upper_rank_eight
from nonsolvable_65536 import nonsolvable_bound
from order_comparison_32768 import main as check_smaller_orders


def main_order_bound():
    neither_normal = s3_bound(13)
    neither_normal[10] = rank_ten_s3()
    return normal_sylow_bound(upper_rank_eight()) + sum(neither_normal.values())


def main():
    check_smaller_orders()
    numerator, denominator = higman_lower(10, 6)
    assert numerator > 2**197 * denominator
    main_order = 49152
    main_upper = main_order_bound()
    assert main_upper * denominator < numerator
    upper_bounds = {}
    for order in range(32769, 65536):
        if order == main_order:
            continue
        solvable = min(fitting_bound(order), minimal_normal_bound(order))
        upper = solvable + nonsolvable_bound(order)
        assert upper * denominator < numerator, order
        upper_bounds[order] = upper
    assert len(upper_bounds) == 32766
    maximum_order = max(upper_bounds, key=upper_bounds.get)
    assert maximum_order == 57344
    assert main_upper <= upper_bounds[maximum_order]
    print('New order comparisons verified', len(upper_bounds) + 1)
    print('Order 49152 upper bound', main_upper)
    print('Largest upper bound at order', maximum_order, upper_bounds[maximum_order])
    print('Order 65536 lower bound', (numerator + denominator - 1) // denominator)


if __name__ == '__main__':
    main()
