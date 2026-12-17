"""Count the nonabelian Frattini terms for the first-rank-five class-four seed."""

from functools import cache
from math import log2

from cohomology_12288 import gaussian
from elementary_central_burnside import partitions
from nonabelian_class_four_m28 import bound as earlier_bound
from nonabelian_class_four_m28 import cohomology_exponent, outer_lifts, per_center
from rank8_high_centers import elementary_quotient_types
from rank_seven_65536 import rank_one_images


def elementary_center_correction(generators):
    exponent = 8
    distinguished_rank = 3
    kernel = 2 * (exponent - 1)
    reduction = 0
    for projected in range(1, generators + 1):
        previous = rank_one_images(exponent, projected, True)
        normalized = 2**distinguished_rank + sum(
            gaussian(distinguished_rank, intersection)
            for intersection in range(min(distinguished_rank, projected) + 1)
        )
        reduction += max(0, previous - normalized) * outer_lifts(generators, kernel, projected)
    extensions = 2**cohomology_exponent(generators, exponent, exponent, 1)
    types = elementary_quotient_types((1,) * exponent, 2)
    return types * extensions * reduction


@cache
def bound(generators=13):
    center_32 = sum(per_center(generators, partition) for partition in partitions(5))
    return earlier_bound(generators) + center_32 - elementary_center_correction(generators)


if __name__ == '__main__':
    total = bound()
    if total >= 2**747:
        raise AssertionError('The nonabelian Frattini seed exceeded the comparison ceiling')
    print('Nonabelian Frattini seed exponent', log2(total))
