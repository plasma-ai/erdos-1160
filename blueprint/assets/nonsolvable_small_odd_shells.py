"""Bound nonsolvable groups in the small odd-part shells."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement
from math import factorial, prod
from pathlib import Path
from sys import stdin

import cohomology_12288
from cohomology_12288 import gl, higman_lower
from fixed_radical_quotient import radical_quotient_bound
from middle_solvable_rank_split import BITS, summed, upper_int
from minimal_normal_65536 import factors
from nonsolvable_2097152 import SIMPLE
from nonsolvable_middle_shells import kernel_exponent, log_upper, upper_exponent

MAX_ODD_PART = 1023
SHORT_PRESENTATIONS = {15, 21}
OPTIONAL_SHORT_PRESENTATIONS = {45, 63}
MAX_M = 102


def even_exponent(order):
    return (order & -order).bit_length() - 1


def radical_free_catalogue():
    small = [(order, outer) for order, outer in SIMPLE
             if order >> even_exponent(order) <= MAX_ODD_PART]
    assert MAX_ODD_PART**11 < 2**110
    assert 15**3 > MAX_ODD_PART
    counts = defaultdict(int)
    for length in (1, 2):
        for indices in combinations_with_replacement(range(len(small)), length):
            order = prod(small[i][0] for i in indices)
            odd_part = order >> even_exponent(order)
            if odd_part > MAX_ODD_PART:
                continue
            outer = prod(small[i][1] for i in indices)
            outer *= prod(factorial(c) for c in Counter(indices).values())
            for index in range(1, outer + 1):
                if outer % index:
                    continue
                quotient = order * index
                if quotient >> even_exponent(quotient) <= MAX_ODD_PART:
                    counts[quotient] += outer**sum(factors(index).values())
    return counts


RADICAL_FREE = radical_free_catalogue()


@cache
def radical_even_cap(odd_part):
    return sum(even_exponent(gl(exponent, p)) for p, exponent in factors(odd_part).items())


def core_free_quotients(odd_part):
    upper = defaultdict(int)
    for order, copies in RADICAL_FREE.items():
        t = even_exponent(order)
        odd = order >> t
        if odd_part % odd:
            continue
        limit = t + radical_even_cap(odd_part // odd)
        for j in range(t, limit + 1):
            upper[j] += copies * radical_quotient_bound(odd_part * 2**j, order)
    return upper


def fixed_sylow(a, odd_part, quotients, kernels):
    """Upper exponent on each group order with the given odd part."""
    pure = kernel_exponent(a, kernels)
    terms = []
    for j, count in quotients.items():
        if j <= a:
            n = a - j
            c = min(log_upper(odd_part*(n+1)), log_upper(3*(odd_part+1))/2)
            exponent = pure + log_upper(count) + j*a + n*(n+c)
            terms.append(upper_int(BITS*exponent))
    if terms:
        generic = upper_int(BITS*upper_exponent(a, odd_part.bit_length(), pure))
        return min(generic, summed(terms))
    return None


def ranked_sylow(a, odd_part, quotients, rank_bounds):
    """Upper exponent using the centralizer of the exact Sylow action."""
    terms = []
    for j, count in quotients.items():
        if j > a:
            continue
        n = a - j
        c = min(2*((odd_part*(n+1))**64).bit_length(),
                ((3*(odd_part+1))**64).bit_length())
        full = (n * (128*n + c) + 7) // 8
        terms_for_rank = []
        for d in range(1, a+1):
            cap = 128*(n + d + j*(j-1)//2) + c
            centralizer = (cap**2 + 4095) // 4096
            terms_for_rank.append(4*rank_bounds[a,d] + BITS*j*d + min(full, centralizer))
        quotient_count = upper_int(BITS*log_upper(count))
        terms.append(quotient_count + summed(terms_for_rank))
    return summed(terms) if terms else None


def kernel_bounds():
    table = Path(cohomology_12288.__file__).with_name('unweighted_finite_kernels.tsv')
    return {int(row[0]): F(int(row[1]), 4) for row in
            (line.split() for line in table.read_text().splitlines()) if len(row) == 7}


def higman_floor(m):
    lower = [higman_lower(d, m-d) for d in range(2*m//3-2, 2*m//3+3)]
    return max((numerator//denominator).bit_length()-1
               for numerator, denominator in lower)


def cumulative_bounds(kernels, rank_bounds, first, last):
    """Absolute exponents for both counts, with and without odd parts 45 and 63."""
    qs = {h: core_free_quotients(h) for h in range(15, MAX_ODD_PART + 1, 2)
          if h not in SHORT_PRESENTATIONS}
    qs = {h: row for h, row in qs.items() if row}
    assert len(RADICAL_FREE) == 62
    assert len(qs) == 57 and sum(map(len, qs.values())) == 261
    assert max(j for row in qs.values() for j in row) == 10
    assert all((a,d) in rank_bounds for a in range(2, last-5) for d in range(1, a+1))
    terms = {h: [] for h in qs}
    for m in range(4, last+1):
        for h, row in qs.items():
            a = m - h.bit_length()
            if a < 2:
                continue
            fixed = fixed_sylow(a, h, row, kernels)
            if fixed is not None:
                ranked = ranked_sylow(a, h, row, rank_bounds)
                terms[h].append(min(fixed, ranked))
        if m < first:
            continue
        broad = summed([value for row in terms.values() for value in row])
        narrow = summed([value for h,row in terms.items()
                         if h not in OPTIONAL_SHORT_PRESENTATIONS for value in row])
        yield m, broad, narrow


def main():
    ranked = {(a,d): quarters for a,d,quarters in
              (tuple(map(int, line.split())) for line in stdin)}
    gaps = {m: (F(higman_floor(m))-F(broad,BITS), F(higman_floor(m))-F(narrow,BITS))
            for m,broad,narrow in cumulative_bounds(kernel_bounds(), ranked, 45, MAX_M)}
    assert all(narrow > 7 for m,(_,narrow) in gaps.items() if m >= 47)
    assert all(broad > 7 for m,(broad,_) in gaps.items() if m >= 56)
    assert all(broad > 8 for m,(broad,_) in gaps.items() if m >= 65)
    least = tuple(min(pair[i] for m,pair in gaps.items() if m >= 65) for i in (0, 1))
    assert least == gaps[65] == (F(8961, 16), F(4587, 4))
    print('Least gaps over 65 <= m <= 102, including and excluding 45 and 63', *least)
    print('Corresponding upper ratios are 2^-560 and 2^-1146')
    print('The two comparisons are below 1/128 from m=56 and m=47, respectively')


if __name__ == '__main__':
    main()
