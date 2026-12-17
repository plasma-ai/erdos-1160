"""Count groups of order 16384 with Frattini rank seven."""

from math import prod

from cohomology_12288 import gaussian
from mixed_16384 import ROWS


# The Sylow involution count gives the second column for each abelian type.
ABELIAN_INVOLUTIONS = (
    ('1111111', 28800), ('111112', 28800), ('11113', 3904),
    ('11122', 19584), ('1114', 576), ('1123', 3648), ('115', 80),
    ('1222', 9600), ('124', 512), ('133', 1056), ('16', 16),
    ('223', 2048), ('25', 80), ('34', 224), ('7', 4),
)


def bounded_rank_subgroups(exponent, maximum_rank=7):
    return sum(gaussian(exponent, rank) for rank in range(min(maximum_rank, exponent) + 1))


def subgroups_from_involutions(involutions, maximum_rank=7):
    return sum(
        prod(involutions - (1 << index) for index in range(rank)) //
        prod((1 << rank) - (1 << index) for index in range(rank))
        for rank in range(min(maximum_rank, involutions.bit_length() - 1) + 1)
    )


def abelian_bound():
    total = 0
    for exponents, involutions in ABELIAN_INVOLUTIONS:
        rank = len(exponents)
        if rank == 7:
            total += gaussian(28, 7)
        else:
            total += 2 * 2**(28 * rank)
        total += subgroups_from_involutions(involutions) * 2**126
        rank_one_groups = 2 * (2**rank - 1) * bounded_rank_subgroups(rank)
        total += rank_one_groups * 2**161
        if rank < 7:
            small_move = 2 * (1 + (2**rank - 1)**2)
            total += subgroups_from_involutions(small_move) * 2**140
    return total


def nonabelian_bound():
    small_center = bounded_rank_subgroups(17) * 2**84
    center_sixteen = bounded_rank_subgroups(18) * 2**84
    center_sixteen += bounded_rank_subgroups(12) * 2**112
    non_elementary_center = bounded_rank_subgroups(17) * 2**105
    non_elementary_center += bounded_rank_subgroups(8) * 2**112
    elementary_center = bounded_rank_subgroups(19) * 2**70
    elementary_center += bounded_rank_subgroups(9) * 2**140
    rank_one_images = 2 * (2**5 - 1) * bounded_rank_subgroups(4)
    most_lifts = max(
        sum(gaussian(9, kernel_rank) * 2**((9 - kernel_rank) * image_rank)
            for kernel_rank in range(8 - image_rank))
        for image_rank in range(1, 5)
    )
    elementary_center += rank_one_images * most_lifts * 2**105
    number_of_types = sum(ROWS[127][:2]) - len(ABELIAN_INVOLUTIONS)
    assert number_of_types == 2313
    return number_of_types * max(
        small_center, center_sixteen, non_elementary_center, elementary_center,
    )


def bound():
    return abelian_bound() + nonabelian_bound()


if __name__ == '__main__':
    d = 7
    result = bound()
    assert result * 2**d < 2**196
    print('Rank seven kernel count', result)
    print('Rank seven after character marking', result * 2**d)
