"""Check the small nonsolvable odd parts using short Sylow presentations."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import comb
from sys import stdin

from cohomology_12288 import gl
from nonsolvable_small_odd_shells import (
    BITS, MAX_ODD_PART, OPTIONAL_SHORT_PRESENTATIONS, RADICAL_FREE, SHORT_PRESENTATIONS,
    core_free_quotients, even_exponent, fixed_sylow, higman_floor, kernel_bounds,
    log_upper, ranked_sylow, summed, upper_int,
)


FAMILIES = {75: {60, 120}, 105: {60, 120, 168, 336}}


def short_quotients(h):
    candidates = {order for order in RADICAL_FREE if h % (order >> even_exponent(order)) == 0}
    if candidates != FAMILIES[h]:
        raise AssertionError(f'Unexpected radical-free quotient orders for h={h}')
    cells = Counter()
    for order in candidates:
        t = even_exponent(order)
        p = h // (order >> t)
        s = even_exponent(p-1)
        for u in range(s+1):
            bound = 1 if u == 0 else 3
            copies = 1 + (order in (120, 336) and u < s)
            cells[t+u, bound] += copies
    return cells


@cache
def module_types(h, dimension):
    generic = comb(h*dimension//2+dimension//2, dimension//2)
    higher = h*dimension//3
    refined = 0
    for copies in range(dimension//2+1):
        remaining = (dimension-2*copies)//3
        refined += comb(copies+2, 2)*comb(higher+remaining, remaining)
    return min(generic, refined)


def short_extension_exponent(a, h, d, j, bound):
    n = a-j
    largest = 0
    for dimension in range(n+1):
        q = min(dimension, d+bound)
        shift = q*(dimension-q)+dimension*(n-dimension)
        count = module_types(h, dimension)*gl(q) << shift
        largest = max(largest, count)
    return BITS*j*d+upper_int(BITS*log_upper(largest))


def short_ranked_sylow(a, h, cases, rank_bounds):
    terms = []
    for (j, bound), count in cases.items():
        if j > a:
            continue
        terms_for_rank = []
        for d in range(1, a+1):
            extension = short_extension_exponent(a, h, d, j, bound)
            terms_for_rank.append(4*rank_bounds[a,d]+extension)
        terms.append(upper_int(BITS*log_upper(count))+summed(terms_for_rank))
    return summed(terms) if terms else None


def compare(rank_bounds, first, last):
    kernels = kernel_bounds()
    omitted = SHORT_PRESENTATIONS | OPTIONAL_SHORT_PRESENTATIONS
    quotients = {h: core_free_quotients(h) for h in range(15, MAX_ODD_PART+1, 2) if h not in omitted}
    quotients = {h: row for h,row in quotients.items() if row}
    short = {h: short_quotients(h) for h in FAMILIES}
    terms = []
    for m in range(4, last+1):
        for h,row in quotients.items():
            a = m-h.bit_length()
            if a < 2:
                continue
            plain = fixed_sylow(a, h, row, kernels)
            if plain is None:
                continue
            ranked = (short_ranked_sylow(a, h, short[h], rank_bounds) if h in short
                      else ranked_sylow(a, h, row, rank_bounds))
            terms.append((min(plain, ranked), a, h))
        if m >= first:
            yield m, F(higman_floor(m))-F(summed([value for value,_,_ in terms]), BITS), max(terms)[1:]


def main():
    rank_bounds = {(a,d): quarters for a,d,quarters in
                   (tuple(map(int, line.split())) for line in stdin)}
    if not all((a,d) in rank_bounds for a in range(2, 42) for d in range(1, a+1)):
        raise AssertionError('The finite rank table does not cover the comparison range')
    gaps = {m: gap for m,gap,_ in compare(rank_bounds, 26, 48)}
    least = min(gaps.values())
    if least != F(107, 8) or gaps[26] != F(223, 16) or gaps[27] != F(333, 16):
        raise AssertionError('Unexpected least Higman gaps')
    print('Least exponent gap over 26 <= m <= 48', least)
    print('Exponent gaps at m=26, 27, 28 and 29', *(gaps[m] for m in range(26, 30)))


if __name__ == '__main__':
    main()
