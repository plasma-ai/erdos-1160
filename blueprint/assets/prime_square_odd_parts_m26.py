"""Count groups with odd parts 25 and 49 in the m=26 comparison."""

from math import log2

from cofactors_15_45 import group_bound
from prime_square_odd_parts_m25 import actions
from screen_16777216 import kernels


def bounds(kernel_bound=kernels):
    return {
        p * p * 2**exponent: sum(
            group_bound(exponent, sylow, frobenius, ranks, kernel_bound)
            for sylow, frobenius, ranks in actions(p)
        )
        for p, exponent in ((5, 21), (7, 20))
    }


def main():
    result = bounds()
    total = sum(result.values())
    if total >= 2**742 or result[49 << 20] >= 2**632:
        raise AssertionError('The prime-square odd parts exceeded the stated bounds')
    for order, upper in result.items():
        print(order, upper, log2(upper))
    print('Total', total, log2(total))


if __name__ == '__main__':
    main()
