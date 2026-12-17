"""Bound the solvable counts with odd parts nine and fifteen at exponent 28."""

from math import log2

from cohomology_12288 import higman_lower
from cofactors_15_45 import small_cofactor_bound
from prime_odd_parts_m27 import kernel_bound


def bounds():
    sylow_exponent = 24
    return {
        odd_part << sylow_exponent: small_cofactor_bound(odd_part, sylow_exponent, kernel_bound)
        for odd_part in (9, 15)
    }


def main():
    counts = bounds()
    numerator, denominator = higman_lower(18, 10)
    total = sum(counts.values())
    if total * denominator * 128 >= numerator:
        raise AssertionError('The combined solvable count exceeded H/128')
    for order, count in counts.items():
        print(order, count, log2(count))
    print('Combined base-two exponent', log2(total))
    print('Fraction of the Higman lower bound', total * denominator / numerator)


if __name__ == '__main__':
    main()
