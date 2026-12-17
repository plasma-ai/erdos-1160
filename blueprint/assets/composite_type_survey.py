"""Count the mixed even orders left by the exponent-27 type screen."""

from collections import Counter
from fractions import Fraction

import composite_type_screen as screen
from cohomology_12288 import higman_lower
from solvable_composite_m25 import odd_parts


def remaining_orders():
    exponent = 27
    lower = max(Fraction(*higman_lower(rank, exponent - rank)) for rank in range(1, exponent))
    last_weight = Fraction((29**1000).bit_length() - 1, 1000)
    original_weights = screen.WEIGHTS
    try:
        screen.WEIGHTS = (*original_weights, last_weight)
        types = screen.failing_types(exponent, lower)
    finally:
        screen.WEIGHTS = original_weights
    return types, {
        odd << two
        for two, word in types
        for odd in odd_parts(word, (2**exponent - 1) >> two)
        if odd << two > 2**(exponent - 1)
    }


if __name__ == '__main__':
    types, orders = remaining_orders()
    if len(types) != 251 or len(orders) != 620:
        raise AssertionError('The numerical order screen was not reproduced')
    print('Explicit orders by 2-part exponent', sorted(Counter((n & -n).bit_length() - 1 for n in orders).items()))
