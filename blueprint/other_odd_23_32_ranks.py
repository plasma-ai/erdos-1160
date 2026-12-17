"""Bound ordinary binary groups by their full lower central layers."""

from functools import cache
import sys

from transition_normal import automorphisms, seed, types
from transition_orbits import gaussian
from main_order_49152 import tighter_profiles
from transition_s3 import cohomology_bound


@cache
def abelianizations(size, rank, exponent):
    return tuple(a for a in types(size, rank) if a[-2] == exponent)


@cache
def initial(size, rank, exponent, derived, first):
    return sum(
        seed(a, b)
        for b in types(derived, first)
        if b[-1] <= exponent
        for a in abelianizations(size, rank, exponent)
    )


@cache
def extensions(dimension, exponent, width):
    total = 0
    for b in types(width):
        if b[-1] > exponent:
            continue
        if b[-1] == 1:
            total += gaussian(dimension, width)
        else:
            total += (1 << (width * dimension)) // automorphisms(b)
    return total


@cache
def layers(size, rank, exponent, derived, group_class, first):
    if group_class == 2:
        return initial(size, rank, exponent, derived, first)
    total = 0
    for width in range(1, derived - first + 1):
        parent = (size + derived - width, rank, derived - width)
        if (group_class - 1, first) not in tighter_profiles(*parent):
            continue
        previous = layers(size, rank, exponent, derived - width, group_class - 1, first)
        if previous:
            dimension = cohomology_bound(*parent, group_class - 1, first)
            total += previous * extensions(dimension, exponent, width)
    return total


@cache
def rank_bound(n, rank):
    if rank in (1, n):
        return 1
    total = len(types(n, rank))
    for size in range(rank, n):
        derived = n - size
        for exponent in range(1, 2 + (size - rank) // 2):
            if abelianizations(size, rank, exponent):
                total += sum(
                    layers(size, rank, exponent, derived, group_class, first)
                    for group_class, first in tighter_profiles(n, rank, derived)
                )
    return total


if __name__ == "__main__":
    first, last = map(int, sys.argv[1:])
    for n in range(first, last + 1):
        for rank in range(1, n + 1):
            print(n, rank, (rank_bound(n, rank) - 1).bit_length(), flush=True)
