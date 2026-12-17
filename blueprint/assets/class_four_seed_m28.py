"""Refine the class-four seed with elementary abelianization at exponent 28."""

from functools import cache
from math import comb, log2

from cohomology_12288 import gaussian, higman_lower, order_three_actions
from elementary_central_burnside import partitions
from nonabelian_class_four_m28 import bound as nonabelian_class_four_bound
from normal_elementary_lifts_m26 import elementary_lifts
from normal_rank_actions_m27 import class_four_seed, class_four_small_action
from rank8_high_centers import elementary_quotient_types
from rank_ten_4194304 import abelian_seeds, frattini_order_1024


def trivial_center_256(rank):
    total = 0
    for partition in partitions(8):
        center_rank = len(partition)
        kernel_exponent = 2 * center_rank - 1
        lifted_actions = sum(
            gaussian(kernel_exponent, size) for size in range(min(kernel_exponent, rank) + 1)
        )
        extensions = 2**(comb(rank + 1, 2) * center_rank)
        total += elementary_quotient_types(partition, 2) * lifted_actions * extensions
    return total


@cache
def bound(rank=13, first=4):
    unrefined = class_four_seed(rank, first)
    original_nonabelian = frattini_order_1024(rank) - sum(abelian_seeds(rank).values())
    nonabelian = original_nonabelian - trivial_center_256(rank)
    if first == 4:
        nonabelian = min(nonabelian, nonabelian_class_four_bound(rank))
    cyclic_four = class_four_small_action(rank, True)
    original_flags = (2**10 - 1) * (2**9 - 1)
    compatible_flags = (2**7 - 1) + (2**7 - 2) * (2**6 - 1)
    revised_cyclic_four = cyclic_four // (original_flags * 2**rank) * compatible_flags
    return unrefined - original_nonabelian + nonabelian - cyclic_four + revised_cyclic_four


if __name__ == '__main__':
    rank = 13
    seed = bound(rank, 4)
    weighted = seed * elementary_lifts(23, rank, 10, 4, 4, 26)
    weighted *= 2**rank + order_three_actions(rank)
    numerator, denominator = higman_lower(18, 10)
    if 2**16 * weighted * denominator >= numerator:
        raise AssertionError('The class-four branch exceeded its comparison allowance')
    print('Class-four seed exponent', log2(seed))
    print('Weighted branch exponent', log2(weighted))
    print('Share of Higman lower bound', weighted * denominator / numerator)
