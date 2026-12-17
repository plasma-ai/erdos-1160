"""Bound the order-three action counts by moving dimension inside a Sylow subgroup."""

from functools import cache
from math import comb, factorial

from cohomology_12288 import gaussian, gl


@cache
def fixed_block_weight(rank):
    return sum(
        gaussian(rank,j)*gaussian(rank-j,j)*gl(j)*2**(rank-2*j)
        for j in range(rank//2+1)
    )


def inversion_pairs(n,d,moving):
    fixed = d-2*moving
    semilinear = gl(moving,4)//gl(moving)
    return fixed_block_weight(fixed)*semilinear*2**((fixed+moving+1)*(n-d))


@cache
def moving_counts(d):
    pairs = d//2
    counts = [0]*(pairs+1)
    for cycles in range(pairs//3+1):
        without_cycles = pairs-3*cycles
        permutations = factorial(pairs)//(factorial(without_cycles)*3**cycles*factorial(cycles))
        tuples = permutations*9**cycles
        for nontrivial in range(without_cycles+1):
            multiplicity = 2*cycles+nontrivial
            counts[multiplicity] += tuples*comb(without_cycles,nontrivial)*2**nontrivial
    return counts


def inversion_weight(n,d):
    return sum(count*inversion_pairs(n,d,moving)
               for moving,count in enumerate(moving_counts(d)) if moving)
