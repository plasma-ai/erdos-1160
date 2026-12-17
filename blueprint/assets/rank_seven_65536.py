"""Count order-65536 groups of Frattini rank seven."""

from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, log2, prod
from pathlib import Path

from cohomology_12288 import gaussian, gl, order_three_actions
from elementary_central_burnside import partitions
from mixed_16384 import ROWS
from rank_seven_32768 import unitriangular_rank_counts


def basis_bound(number, rank):
    if number < 2**rank:
        return 0
    return prod(number - 2**i for i in range(rank)) // gl(rank)


def subgroup_bound(exponent):
    return sum(gaussian(exponent, rank) for rank in range(1 + min(7, exponent)))


def involution_bound(number):
    return sum(basis_bound(number, rank) for rank in range(8))


@cache
def lift_bound(kernel_exponent, image_rank):
    return sum(
        gaussian(kernel_exponent, rank) * 2**((kernel_exponent - rank) * image_rank)
        for rank in range(1 + min(kernel_exponent, 7 - image_rank))
    )


def lifted_involution_bound(kernel_exponent, number):
    return sum(basis_bound(number, rank) * lift_bound(kernel_exponent, rank)
               for rank in range(1, 8))


def rank_one_images(rank, image_rank, elementary=False):
    dimension = rank - int(elementary)
    return 2 * (2**rank - 1) * gaussian(dimension, image_rank) if image_rank <= dimension else 0


def lifted_rank_one_bound(kernel_exponent, rank, elementary=False):
    return sum(rank_one_images(rank, s, elementary) * lift_bound(kernel_exponent, s)
               for s in range(1, 8))


def negation_neighborhood(rank):
    return 2 * (1 + (2**rank - 1)**2)


@cache
def small_deviation_count(partition):
    """Count all Sylow endomorphism perturbations with image of size at most four."""
    order = 2**sum(partition)
    shifts = tuple(sum(partition[:i]) for i in range(len(partition)))
    masks = tuple((1 << exponent) - 1 for exponent in partition)

    def add(x, y):
        return sum(
            ((((x >> shift) + (y >> shift)) & mask) << shift)
            for shift, mask in zip(shifts, masks, strict=True)
        )

    torsion = {x for x in range(order) if not add(x, x)}
    cyclic = set()
    for x in range(order):
        double = add(x, x)
        if double and double in torsion:
            cyclic.add(frozenset((0, x, double, add(x, double))))
    involutions = torsion - {0}
    elementary = {frozenset((0, x, y, x ^ y)) for x, y in combinations(involutions, 2)}
    forbidden = tuple(sum(1 << shift for shift in shifts[j:]) for j in range(len(shifts)))

    def column_choices(subgroup, column):
        return sum(
            not (x & forbidden[column]) and (partition[column] > 1 or x in torsion)
            for x in subgroup
        )

    def maps_into(subgroup):
        return prod(column_choices(subgroup, j) for j in range(len(partition)))

    return (1 + sum(maps_into((0, t)) for t in involutions)
            + sum(maps_into(subgroup) for subgroup in elementary | cyclic))


def abelian_bound():
    path = Path(__file__).with_name('abelian_involutions_512.txt')
    involutions = {
        tuple(map(int, partition)): int(total)
        for partition, total in map(str.split, path.read_text().splitlines())
    }
    assert len(involutions) == 30
    terms = {}
    for partition, full in involutions.items():
        rank = len(partition)
        if rank == 9:
            high_exponent = 147
        elif rank == 8:
            high_exponent = 154
        elif rank == 7:
            high_exponent = 161
        else:
            high_exponent = 126 + 7 * rank
        low = min(full, small_deviation_count(partition))
        sparse = min(low, negation_neighborhood(rank))
        sparse_exponent = max(147 + 7 * min(rank, 6), 196 if rank == 7 else 0)
        small_rank_one = sum(rank_one_images(rank, s, rank == 9) for s in range(1, 8))
        terms[partition] = (
            2 * 2**(28 * rank)
            + involution_bound(full) * 2**high_exponent
            + involution_bound(low) * 2**182
            + involution_bound(sparse) * 2**sparse_exponent
            + small_rank_one * 2**(168 + 7 * min(rank, 7))
        )
    return sum(terms.values())


def small_center_bound(center_exponent):
    quotient = 9 - center_exponent
    outer = 36 - quotient
    kernel = min(outer, quotient * center_exponent + comb(quotient, 2) - quotient)
    return (subgroup_bound(kernel) * 2**(28 * center_exponent)
            + subgroup_bound(outer) * 2**(28 * (center_exponent - 1)))


def center_order_32():
    elementary = (
        subgroup_bound(22) * 2**140 + subgroup_bound(32) * 2**70
        + lifted_rank_one_bound(22, 5, True) * 2**105
    )
    other = (
        (lift_bound(18, 0) + lift_bound(18, 1)) * 2**112
        + subgroup_bound(28) * 2**105
    )
    return max(elementary, other)


def center_order_64():
    elementary = (
        lift_bound(18, 0) * 2**168
        + lifted_involution_bound(18, 1952) * 2**98
        + lifted_rank_one_bound(18, 6, True) * 2**133
    )
    other = (
        (lift_bound(15, 0) + lift_bound(15, 1)) * 2**140
        + lifted_involution_bound(15, 1952) * 2**98
        + lifted_involution_bound(15, min(1952, negation_neighborhood(5))) * 2**112
        + lifted_rank_one_bound(15, 5) * 2**133
    )
    return max(elementary, other)


def index_four_types(partition):
    """Bound central extensions of C2^2 by this center, up to center isomorphisms."""
    return prod(sum(gaussian(3, rank) for rank in range(1 + min(3, multiplicity)))
                for multiplicity in Counter(partition).values())


def center_order_128():
    elementary = (
        lift_bound(13, 0) * 2**196
        + lifted_involution_bound(13, 28800) * 2**91
        + lifted_involution_bound(13, sum(unitriangular_rank_counts(7)[:3])) * 2**126
        + lifted_rank_one_bound(13, 7, True) * 2**161
    )
    total = index_four_types((1,) * 7) * elementary
    for partition in partitions(7):
        rank = len(partition)
        if rank == 7:
            continue
        kernel = 2 * rank - 1
        per_type = (
            (lift_bound(kernel, 0) + lift_bound(kernel, 1)) * 2**(28 * rank)
            + lifted_involution_bound(kernel, 28800) * 2**126
            + lifted_involution_bound(kernel, negation_neighborhood(rank)) * 2**140
            + lifted_rank_one_bound(kernel, rank) * 2**161
        )
        total += index_four_types(partition) * per_type
    return total


def nonabelian_bound():
    types = sum(ROWS[511][:2]) - 30
    assert types == 10_494_183
    max_per_type = max(*(small_center_bound(i) for i in range(1, 5)),
                       center_order_32(), center_order_64())
    return types * max_per_type + center_order_128()


@cache
def bound():
    return abelian_bound() + nonabelian_bound()


if __name__ == '__main__':
    result = bound()
    weighted = result * (2**7 + order_three_actions(7))
    assert weighted < 2**289
    print('Rank seven kernel upper bound', result, log2(result))
    print('Rank seven weighted normal Sylow upper bound', weighted, log2(weighted))
