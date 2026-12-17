"""Bound order-2^17 groups of rank seven with small nonabelian Frattini center."""

from collections import Counter
from functools import cache
from itertools import product
from math import comb, log2

from elementary_central_burnside import partitions
from mixed_16384 import ROWS
from rank_seven_32768 import unitriangular_rank_counts
from rank_seven_65536 import basis_bound, lift_bound, lifted_rank_one_bound


@cache
def element_model(partition):
    shifts = tuple(sum(partition[:i]) for i in range(len(partition)))
    masks = tuple((1 << exponent) - 1 for exponent in partition)
    order = 1 << sum(partition)
    generators = tuple(1 << shift for shift in shifts)

    def add(x, y):
        return sum(
            ((((x >> shift) + (y >> shift)) & mask) << shift)
            for shift, mask in zip(shifts, masks, strict=True)
        )

    def images(col):
        before = sum(generators[:col])
        candidates = []
        for x in range(order):
            if x & (sum(generators) ^ before) != generators[col]:
                continue
            if any(
                (x >> shift) & mask & ((1 << max(exponent - partition[col], 0)) - 1)
                for shift, mask, exponent in zip(shifts, masks, partition, strict=True)
            ):
                continue
            candidates.append(x)
        return candidates

    def closure(values):
        span = {0}
        for value in values:
            if value in span:
                continue
            old = span.copy()
            shifted = {add(x, value) for x in old}
            while not shifted <= span:
                span.update(shifted)
                shifted = {add(x, value) for x in shifted}
        return span

    return shifts, masks, generators, add, images, closure


@cache
def involutions(partition):
    shifts, masks, generators, add, images, closure = element_model(partition)
    profile = Counter()
    choices = [images(i) for i in range(len(partition))]
    for columns in product(*choices):
        def apply(x):
            value = 0
            for shift, mask, image in zip(shifts, masks, columns, strict=True):
                for _ in range((x >> shift) & mask):
                    value = add(value, image)
            return value
        if any(apply(image) != g for image, g in zip(columns, generators, strict=True)):
            continue
        minus = tuple(
            add(image, mask << shift)
            for image, mask, shift in zip(columns, masks, shifts, strict=True)
        )
        plus = tuple(add(image, g) for image, g in zip(columns, generators, strict=True))
        minus_exponent = len(closure(minus)).bit_length() - 1
        plus_exponent = len(closure(plus)).bit_length() - 1
        torsion_image = tuple(
            apply(g << (exponent - 1)) ^ (g << (exponent - 1))
            for g, exponent in zip(generators, partition, strict=True)
        )
        fixed_rank = len(partition) - (len(closure(torsion_image)).bit_length() - 1)
        cohomology_rank = sum(partition) - minus_exponent - plus_exponent
        assert 0 <= cohomology_rank <= fixed_rank
        profile[minus_exponent, 21 * fixed_rank + 7 * cohomology_rank] += 1
    if all(exponent == 1 for exponent in partition):
        assert tuple(
            profile[image_rank, 28 * len(partition) - 35 * image_rank]
            for image_rank in range(len(partition) // 2 + 1)
        ) == tuple(unitriangular_rank_counts(len(partition))[:len(partition) // 2 + 1])
    return profile


def per_type_bound(partition):
    exponent = sum(partition)
    rank = len(partition)
    quotient = 10 - exponent
    kernel = quotient * rank + comb(quotient, 2) - quotient
    kernel = min(kernel, 45 - quotient)
    total = lift_bound(kernel, 0) * 2**(28 * rank)
    profile = involutions(partition)
    if exponent == rank:
        total += lifted_rank_one_bound(kernel, rank, True) * 2**(28 * rank - 35)
        table = Counter({cohom: count for (minus, cohom), count in profile.items() if minus >= 2})
    else:
        table = Counter()
        for (_, cohom), count in profile.items():
            if cohom < 28 * rank:
                table[cohom] += count
        top = profile.total() - table.total()
        total += sum(
            basis_bound(top, image_rank) * lift_bound(kernel, image_rank)
            for image_rank in range(1, 8)
        ) * 2**(28 * rank)
    for h in table:
        count = sum(c for (_, cohom), c in profile.items() if cohom >= h)
        total += sum(
            basis_bound(count, image_rank) * lift_bound(kernel, image_rank)
            for image_rank in range(1, 8)
        ) * 2**h
    return total


def bound():
    types = sum(ROWS[1023][:2]) - 42
    by_center = {
        partition: per_type_bound(partition)
        for size in range(1, 7) for partition in partitions(size)
    }
    return types * max(by_center.values())


if __name__ == '__main__':
    for size in range(1, 7):
        key = max(partitions(size), key=per_type_bound)
        print(size, key, log2(per_type_bound(key)), flush=True)
    result = bound()
    assert result * 209 < 2**354
    print('Small-center bound', result, log2(result))
    print('Weighted small-center bound', result * 209, log2(result * 209))
