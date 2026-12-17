"""Exact upper bound for the groups of order 2 times 3 to the fifteenth."""

from math import log2


def bound():
    total = 0
    linear_two_part = 1
    for rank in range(1, 16):
        factor = 3**rank - 1
        linear_two_part *= factor & -factor
        kernel_count = 3**(15 * rank * (15 - rank) // 2)
        total += kernel_count * linear_two_part
    return total


if __name__ == '__main__':
    upper = bound()
    if upper >= 2**687:
        raise AssertionError('The exact upper bound exceeded 2^687')
    print('Order', 2 * 3**15, 'upper exponent', log2(upper))
