"""Verify the cumulative upper-half comparison at m=14, 15, and 16."""

from cohomology_12288 import gaussian, gl, higman_lower, prime_part
from corank_four_bounds import upper_rank_nine, upper_rank_ten
from fitting_65536 import ROWS, bound as fitting_bound, minimal_normal_bound, prior
from nonsolvable_65536 import nonsolvable_bound
from order_comparison_65536 import main_order_bound
from tensor_kernel_bounds import kernel_bound


def order_57344_bound():
    high_ranks = {9: upper_rank_nine(), 10: upper_rank_ten()}
    normal_sylow = sum(
        min(kernel_bound(13, rank), high_ranks.get(rank, kernel_bound(13, rank)))
        * (2**rank + prime_part(gl(rank), 7))
        for rank in range(1, 14)
    )
    neither_normal = 0
    for rank in range(6, 13):
        odd_actions = prime_part(gl(rank), 7)
        lift_count = 2**(rank * (12 - rank) + 12)
        for multiplicity in range(1, rank // 6 + 1):
            fixed = rank - 6 * multiplicity
            involutions = sum(
                gaussian(fixed, r) * gaussian(fixed - r, r) * gl(r)
                for r in range(fixed // 2 + 1)
            )
            linear_inverters = involutions * gl(multiplicity, 8)
            neither_normal += (
                kernel_bound(12, rank) * odd_actions * linear_inverters * lift_count
            )
    return normal_sylow + neither_normal


def old_order_bound(order):
    if order in prior:
        return prior[order]
    exact = ROWS[order - 1][:2]
    assert min(exact) >= 0
    return sum(exact)


def new_order_bound(order, main_bounds):
    if order in main_bounds:
        return main_bounds[order]
    solvable = min(fitting_bound(order), minimal_normal_bound(order))
    return solvable + nonsolvable_bound(order)


def main():
    order_57344 = order_57344_bound()
    assert order_57344 < 2**163
    main_bounds = {49152: main_order_bound(), 57344: order_57344}
    print('Order 57344 upper bound', order_57344)
    for m, d, w in ((14, 9, 5), (15, 9, 6), (16, 10, 6)):
        upper = sum(
            old_order_bound(n) if m < 16 else new_order_bound(n, main_bounds)
            for n in range(2**(m - 1) + 1, 2**m)
        )
        numerator, denominator = higman_lower(d, w)
        assert upper * denominator < numerator
        print(m, 'cumulative upper', upper)
        print(m, 'power-of-two lower', (numerator + denominator - 1) // denominator)


if __name__ == '__main__':
    main()
