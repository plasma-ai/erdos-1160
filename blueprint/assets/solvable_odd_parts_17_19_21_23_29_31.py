"""Verify six solvable odd parts with the fixed-quotient comparison."""

from cohomology_12288 import higman_lower
from solvable_odd_parts_at_least_33 import compare_fixed, higman


def comparator(m):
    ratios = [higman_lower(d, m-d) for d in range(2*m//3-2, 2*m//3+3)]
    return max(higman(m), max((numerator//denominator).bit_length()-1
                             for numerator, denominator in ratios))


def main():
    gap = compare_fixed(64, 17, 31, 26, excluded=(25, 27), comparator=comparator)
    assert gap > 6
    print('The six odd parts contribute below g(2^m)/1024 for m=26..64.')


if __name__ == '__main__':
    main()
