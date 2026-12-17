"""Count class-two groups by their abelianization and derived type."""

from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, prod

from cohomology_12288 import gaussian, gl
from elementary_central_burnside import partitions
from order_12582912 import shear_orbit_count


@cache
def automorphism_count(partition):
    endomorphism_exponent = sum(min(a, b) for a in partition for b in partition)
    multiplicities = Counter(partition).values()
    return 2**(endomorphism_exponent - sum(count**2 for count in multiplicities)) * prod(
        gl(count) for count in multiplicities
    )


@cache
def abelianizations(rank, excess):
    return tuple((1,) * (rank - len(partition)) + tuple(part + 1 for part in partition)
                 for partition in partitions(excess) if len(partition) <= rank)


@cache
def bound(rank, excess, derived, first):
    if excess == 0:
        return shear_orbit_count(rank, derived)
    relations = comb(rank + 1, 2)
    if excess == 1:
        return gaussian(relations, derived)
    count = 0
    for abelianization in abelianizations(rank, excess):
        exterior = sorted(min(a, b) for a, b in combinations(abelianization, 2))
        if first > len(exterior):
            continue
        capacity = exterior[-first:]
        for layer in partitions(derived):
            if len(layer) != first or any(a > b for a, b in zip(layer, capacity, strict=True)):
                continue
            if first == derived:
                count += gaussian(relations, first)
                continue
            exponent = sum(min(a, b) for a in (*abelianization, *exterior) for b in layer)
            count += 2**exponent // automorphism_count(layer)
    return count
