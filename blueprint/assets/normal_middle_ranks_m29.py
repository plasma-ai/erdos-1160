"""Extend the established ranks ten and eleven normal Sylow counts to order 3*2^27."""

from functools import cache
from math import log2
from unittest.mock import patch

import normal_rank_thirteen_m28 as previous
from cohomology_12288 import higman_lower


TARGET = 27


@cache
def bounds():
    caches = (previous.branch_bounds, previous.central_lift_cost, previous.layer_lifts)
    for function in caches:
        function.cache_clear()
    try:
        with patch.object(previous, 'TARGET', TARGET):
            return {rank: previous.bound(rank) for rank in (10, 11)}
    finally:
        for function in caches:
            function.cache_clear()


if __name__ == '__main__':
    total = sum(bounds().values())
    numerator, denominator = higman_lower(19, 10)
    if 256 * total * denominator >= numerator:
        raise AssertionError('The middle-rank subtotal exceeded one two hundred fifty-sixth of the comparison')
    print('Weighted rank exponents', [log2(count) for count in bounds().values()])
    print('Fraction of Higman lower bound', total * denominator / numerator)
