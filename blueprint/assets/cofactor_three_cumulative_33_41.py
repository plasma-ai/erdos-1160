"""Compare cumulative odd-part-three counts from the certified top counts."""

from fractions import Fraction
from functools import cache

from cohomology_12288 import higman_lower


@cache
def higman_comparator(m):
    return max(Fraction(*higman_lower(rank,m-rank)) for rank in range(1,m))


def bounds():
    cumulative = higman_comparator(32)
    result = {}
    for m in range(33,42):
        comparator = higman_comparator(m)
        cumulative += comparator/32
        if 16*cumulative >= comparator:
            raise AssertionError(f'Cumulative odd part three bound fails at m={m}')
        result[m] = cumulative
    return result


if __name__ == '__main__':
    verified = bounds()
    print('Cumulative odd part three bound below H_m/16 at',*verified)
