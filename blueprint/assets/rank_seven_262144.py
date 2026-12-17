"""Bound rank-seven 2-groups of order 262144 by central quotients."""

from math import comb, log2

from abelian_262144 import bound as abelian_frattini
from cohomology_12288 import gaussian, higman_lower, order_three_actions
from elementary_central_burnside import partitions
from mixed_16384 import ROWS
from radical_tensor_32768 import extension_exponent
from rank7_center128 import bound as center_128
from rank7_center256 import bound as center_256
from rank7_small_centers import per_type_bound
from rank_six_65536 import profiles


def quotient_types_at_elementary_center():
    quotient_exponent = 4
    center_rank = 6
    relators = comb(quotient_exponent + 1, 2)
    quotient_types = sum(ROWS[2**quotient_exponent - 1][:2])
    assert quotient_types == 14
    return quotient_types * sum(gaussian(relators, r) for r in range(center_rank + 1))


def bound():
    elementary_center = (1,) * 6
    small_centers = [
        per_type_bound(partition)
        for size in range(1, 7) for partition in partitions(size)
        if partition != elementary_center
    ]
    group_types = sum(ROWS[1023][:2]) - 42
    usual = group_types * max(small_centers)
    usual += quotient_types_at_elementary_center() * per_type_bound(elementary_center)
    special = abelian_frattini(7) + center_256()
    usual += special + center_128()

    max_usual = 0
    max_special = 0
    for k in range(11):
        for group_class, first in profiles(17, 7, k):
            exponent = extension_exponent(17, 7, k, group_class, first)
            if k == 10 and (group_class <= 3 or (group_class, first) == (4, 2)):
                max_special = max(max_special, exponent)
            else:
                max_usual = max(max_usual, exponent)
    assert (max_usual, max_special) == (70, 72)
    return usual * 2**max_usual + special * 2**max_special


if __name__ == '__main__':
    result = bound()
    weighted = result * (2**7 + order_three_actions(7))
    numerator, denominator = higman_lower(13, 7)
    assert weighted * denominator < numerator
    print('Weighted rank-seven bound', weighted, log2(weighted))
