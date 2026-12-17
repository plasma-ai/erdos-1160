"""Bound the solvable counts at odd parts 45 and 51 at exponent 28."""

from math import log2

from cohomology_12288 import higman_lower
from cofactors_15_45 import actions_45, group_bound
from order_6684672 import bound as bound_51
from prime_odd_parts_m28 import kernel_bound


SYLOW_EXPONENT = 22


def bounds():
    return {
        45 << SYLOW_EXPONENT: sum(group_bound(SYLOW_EXPONENT, *profile, kernel_bound)
                                 for profile in actions_45()),
        51 << SYLOW_EXPONENT: bound_51(sylow_exponent=SYLOW_EXPONENT, kernel_bound=kernel_bound),
    }


def main():
    counts = bounds()
    numerator, denominator = higman_lower(18, 10)
    if 128 * sum(counts.values()) * denominator >= numerator:
        raise AssertionError('The odd-part 45 and 51 subtotal exceeds H/128')
    for order, count in counts.items():
        print('Order', order, 'solvable upper exponent', log2(count))
    print('Combined solvable upper exponent', log2(sum(counts.values())))


if __name__ == '__main__':
    main()
