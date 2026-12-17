"""Verify cumulative group counts for the odd parts five and seven."""

from fractions import Fraction
from functools import cache
from math import prod
from unittest.mock import patch

import normal_rank_thirteen_m29 as middle_ranks
from cofactor_three_m25 import normal_sylow_bounds as bounds_at_23
from cofactor_three_m26 import normal_sylow_bounds as bounds_at_24
from cofactor_three_m27 import normal_sylow_bounds as bounds_at_25
from cofactor_three_m28 import normal_sylow_bounds as bounds_at_26
from cofactor_three_m29 import normal_sylow_bounds as bounds_at_27
from cofactor_27_middle import kernel_counts
from cohomology_12288 import gl, higman_lower, order_three_actions, prime_part
from normal_low_ranks_30_to_52 import bounds as low_rank_bounds


FIRST = 28
LAST = 65
FRACTION_EXPONENT = 9


@cache
def transferred_middle_ranks(exponent):
    recurrence_caches = (
        middle_ranks.branch_bounds, middle_ranks.central_lift_cost, middle_ranks.layer_lifts,
    )
    for function in recurrence_caches:
        function.cache_clear()
    try:
        with patch.object(middle_ranks, 'TARGET', exponent):
            return {rank: middle_ranks.bound(rank) for rank in range(10, 14)}
    finally:
        for function in recurrence_caches:
            function.cache_clear()


def with_refinements(generic):
    detailed = {
        23: bounds_at_23,
        24: bounds_at_24,
        25: bounds_at_25,
        26: bounds_at_26,
        27: bounds_at_27,
    }

    @cache
    def upper(exponent, rank):
        estimate = generic(exponent, rank)
        if exponent in detailed:
            weighted = detailed[exponent]()[rank]
        elif 28 <= exponent <= 38 and rank <= 9:
            weighted = low_rank_bounds(exponent + 2)[rank]
        elif 28 <= exponent <= 38 and rank <= 13:
            weighted = transferred_middle_ranks(exponent)[rank]
        else:
            return estimate
        raw, remainder = divmod(weighted, 2**rank + order_three_actions(rank))
        if remainder:
            raise AssertionError('The weighted count must be divisible by the normal Sylow action weight')
        return min(estimate, raw)

    return upper


def block_counts(dimension, largest):
    if largest == 1:
        yield (dimension,)
        return
    for count in range(dimension//largest+1):
        for smaller in block_counts(dimension-count*largest, largest-1):
            yield (*smaller,count)


@cache
def weighted_unipotents(dimension, largest):
    group_size = gl(dimension)
    total = 0
    for counts in block_counts(dimension, largest):
        column_squares = sum(sum(counts[i:])**2 for i in range(largest))
        multiplicity_squares = sum(count**2 for count in counts)
        part = prod(gl(count) for count in counts)
        centralizer = part << (column_squares-multiplicity_squares)
        total += (group_size//centralizer) << sum(counts)
    return total


@cache
def nonnormal_weight(prime, j, n, rank):
    degree = 4 if prime == 5 else 6
    coefficients = []
    width = n-rank
    for multiplicity in range(1,rank//degree+1):
        fixed = rank-degree*multiplicity
        if prime == 5:
            moving = gl(multiplicity,16)//gl(multiplicity, 2**(4//2**j))
            generators = fixed+multiplicity
        else:
            moving = gl(multiplicity,8)
            generators = fixed+2*multiplicity
        coefficients.append(
            (weighted_unipotents(fixed,2**j)*moving) << ((generators+1)*width)
        )
    return prime_part(gl(rank),prime)*max(coefficients,default=0)


def count_for_order(a, prime, kernels):
    sylow_size = 4 if prime == 5 else 2
    result = sum(
        kernels(a,d)*(sylow_size**d+prime_part(gl(d),prime))
        for d in range(1,a+1)
    )
    for j in range(1,sylow_size.bit_length()):
        n = a-j
        result += sum(
            kernels(n,d)*nonnormal_weight(prime,j,n,d)
            for d in range(1,n+1)
        )
    return result


def verify(kernels):
    if weighted_unipotents(2,2) != 10 or weighted_unipotents(2,4) != 10:
        raise AssertionError('The weighted count at rank two must be ten')
    cumulative = 2  # The two prime-order groups.
    certificates = {}
    for a in range(1,LAST-2):
        cumulative += sum(count_for_order(a,prime,kernels) for prime in (5,7))
        m = a+3
        if m < FIRST:
            continue
        lower = max(Fraction(*higman_lower(d,m-d)) for d in range(1,m))
        if (cumulative*lower.denominator << FRACTION_EXPONENT) >= lower.numerator:
            raise AssertionError(f'Odd parts five and seven exceed their cumulative allowance at m={m}')
        certificates[m] = cumulative
        print(f'm={m}: verified cumulative count below H/2^{FRACTION_EXPONENT}', flush=True)
    return certificates


if __name__ == '__main__':
    verify(with_refinements(kernel_counts(LAST-3)))
