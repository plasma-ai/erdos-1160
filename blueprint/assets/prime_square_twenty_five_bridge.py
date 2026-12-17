"""Verify cumulative odd-part-25 estimates with bounds on the moving blocks."""

from functools import cache
from math import log2, prod

from cofactors_15_45 import presentation
from cohomology_12288 import gl, prime_part
from middle_solvable_rank_split import higman
from odd_cofactor_262144 import element_order, profiles, subgroups
from prime_square_odd_parts_m25 import actions
from solvable_odd_parts_at_least_33 import BITS, tables


@cache
def restricted_unipotent_count(dimension, degree, maximum_order):
    """Enumerate only Jordan partitions that obey the order bound."""
    field = 2**degree
    group_order = gl(dimension, field)
    total = 0
    for multiplicities in profiles(tuple(range(1, maximum_order + 1)), dimension):
        columns = sum(sum(multiplicities[i:])**2 for i in range(maximum_order))
        squares = sum(multiplicity**2 for multiplicity in multiplicities)
        centralizer = field**(columns - squares)
        centralizer *= prod(gl(m, field) for m in multiplicities)
        total += group_order // centralizer
    return total


@cache
def quotient_profiles(sylow):
    counts = []
    for quotient in subgroups(sylow):
        generators, relations = presentation(quotient)
        generator_orders = tuple(map(element_order, generators))
        counts.append((len(quotient).bit_length() - 1, generator_orders, relations))
    return tuple(counts)


def order_bound(sylow_exponent, sylow, odd_rank, kernels):
    total = sum(kernels(sylow_exponent, rank) * len(sylow)**rank
                for rank in range(1, sylow_exponent + 1))
    for j, generator_orders, relations in quotient_profiles(sylow):
        n = sylow_exponent - j
        generator_count = len(generator_orders)
        for rank in range(4, n + 1):
            width = n - rank
            largest = 0
            for moving in range(4, rank + 1, 4):
                fixed = rank - moving
                fixed_matrices = prod(restricted_unipotent_count(fixed, 1, order)
                                      for order in generator_orders)
                exponent = generator_count * (moving*moving//4 + (fixed + moving//4)*width)
                exponent += relations * (fixed + width)
                largest = max(largest, fixed_matrices << exponent)
            total += kernels(n, rank) * prime_part(gl(rank), 5)**odd_rank * largest
    return total


def bounds(first, last):
    _, ranks = tables(last - 5)
    action_profiles = tuple((tuple(sylow), prime_ranks[0][1])
                            for sylow, _, prime_ranks in actions(5))

    def kernels(exponent, rank):
        ceiling = (ranks[exponent, rank] + BITS - 1) // BITS
        return 2**ceiling

    for m in range(first, last + 1):
        maximum_exponent = m - 5
        upper = sum(order_bound(maximum_exponent, sylow, odd_rank, kernels)
                    for sylow, odd_rank in action_profiles)
        yield m, (maximum_exponent + 1) * upper


def main():
    for m, upper in bounds(29, 64):
        lower = higman(m)
        if 2**189 * upper >= 2**(lower.numerator // lower.denominator):
            raise AssertionError(f'The cumulative odd-part-25 count exceeded 2^J/2^189 at m={m}')
        print(m, 'bit margin', float(lower) - log2(upper), flush=True)


if __name__ == '__main__':
    main()
