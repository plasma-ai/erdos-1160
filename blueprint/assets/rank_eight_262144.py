"""Count the Frattini rank-eight groups of order 262144."""

from functools import cache
from math import log2

from abelian_262144 import bound as abelian_bound
from cohomology_12288 import order_three_actions
from rank8_high_centers import bound as high_centers_bound
from rank8_small_centers import bound as small_centers_bound


@cache
def branch_bounds():
    return {
        'Abelian Frattini subgroup': abelian_bound(),
        'Frattini centers of order 128 or 256': high_centers_bound(),
        'Frattini centers of order at most 64': small_centers_bound(),
    }


def bound():
    return sum(branch_bounds().values())


if __name__ == '__main__':
    action_factor = 2**8 + order_three_actions(8)
    assert action_factor == 499
    for branch, count in branch_bounds().items():
        print(branch, count, log2(count), flush=True)
    result = bound()
    weighted = result * action_factor
    assert weighted < 2**407
    print('Rank-eight bound', result, log2(result))
    print('Weighted rank-eight bound', weighted, log2(weighted))
