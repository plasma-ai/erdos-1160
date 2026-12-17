"""Check cumulative odd parts nine and fifteen at exponents 28 through 64."""

from fractions import Fraction
from functools import cache
from math import log2, prod

import odd_cofactor_262144 as coset
from cofactor_three_m25 import sylow_weight
from cofactor_three_m28 import normal_sylow_bounds
from cofactors_15_45 import presentation
from cofactors_9_15_repaired_finite import rank_table, upper_int
from cohomology_12288 import gl, higman_lower, prime_part
from cumulative_131072 import disjoint_family_limit
from klein_four_linear_actions import linear_action_bound
from prime_odd_parts_m28 import kernel_bound as previous


def rank_bounds(last):
    rows = rank_table(last)

    @cache
    def bound(n, d):
        if n <= 25:
            return previous(n, d)
        if n == 26:
            count, remainder = divmod(normal_sylow_bounds()[d], sylow_weight(d))
            if remainder:
                raise AssertionError('The rank count must divide by the prescribed weight')
            return count
        if d in (1, n):
            return 1
        return 2**upper_int(rows[n, d])

    return bound


def quotient_count(sylow_exponent, sylow, frobenius, action_ranks, kernel_bound):
    types, _ = coset.characters(frobenius)
    degrees = tuple(map(len, types))
    total = sum(kernel_bound(sylow_exponent, rank) * len(sylow)**rank
                for rank in range(1, sylow_exponent + 1))
    for quotient in coset.subgroups(sylow):
        n = sylow_exponent - (len(quotient).bit_length() - 1)
        generators, relations = presentation(quotient)
        klein_four = len(quotient) == 4 and len(generators) == 2
        for rank in range(2, n + 1):
            largest = 0
            for profile in coset.profiles(degrees, rank):
                fixed = profile[0]
                if fixed == rank:
                    continue
                linear = prod(coset.linear_choices(frobenius, gen, profile) for gen in generators)
                if klein_four:
                    independent = coset.unipotent_count(fixed, 1, 2)**2
                    linear = linear // independent * min(independent, linear_action_bound(fixed))
                lifts = len(generators) * sum(profile) * (n - rank) + relations * (fixed + n - rank)
                largest = max(largest, linear * 2**lifts)
            actions = prod(prime_part(gl(rank), p)**count for p, count in action_ranks)
            total += kernel_bound(n, rank) * actions * largest
    return total


def main():
    first, last = 28, 64
    kernel_bound = rank_bounds(last - 4)
    print('Rank bounds ready', flush=True)
    total = 0
    for a in range(1, last - 3):
        total += sum(quotient_count(a, sylow, frobenius, ranks, kernel_bound)
                     for h, sylow, frobenius, ranks in coset.actions() if h in (9, 15))
        m = a + 4
        if m < first:
            continue
        rank = max(range(1, m), key=lambda d: Fraction(*higman_lower(d, m - d)))
        lower = Fraction(*disjoint_family_limit(rank, m - rank))
        gap = log2(lower.numerator) - log2(total * lower.denominator)
        print(m, gap, 2**17 * total < lower, flush=True)
        if 2**17 * total >= lower:
            raise AssertionError(f'The odd parts nine and fifteen exceed T/2^17 at m={m}')


if __name__ == '__main__':
    main()
