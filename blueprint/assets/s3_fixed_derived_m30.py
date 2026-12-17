"""Bound neither-normal groups whose order-three action fixes the derived subgroup."""

from functools import cache
from math import log2

from cohomology_12288 import higman_lower
from elementary_central_burnside import partitions
from s3_early_bridge import bounded_partitions
from s3_fixed_frattini_m30 import fixed_frattini_bound, marked_groups


@cache
def fixed_exterior(powers):
    factors = list(powers)
    for index, power in enumerate(powers):
        for earlier in powers[:index]:
            factors.extend((min(earlier, power),)*2)
    return tuple(sorted(factors, reverse=True))


def central_choices(powers, exponent):
    factors = fixed_exterior(powers)
    total = 0
    for width in range(exponent):
        for kernel in bounded_partitions(width, powers[-1]):
            if len(kernel) > len(factors):
                continue
            if any(a > b for a, b in zip(reversed(kernel), factors)):
                continue
            extensions = sum(min(a, b) for a in kernel for b in factors)
            conjugation_lifts = 2*len(powers)*width
            marking = len(kernel)*exponent
            total += 2**(extensions+conjugation_lifts+marking)
    return total


@cache
def fixed_derived_bound(m):
    n = m-3
    total = fixed_frattini_bound(m)
    for length in range(2, n//2+1):
        exponent = n-2*length+1
        total += marked_groups(exponent) * sum(
            central_choices(powers, exponent)
            for powers in partitions(length)
            if powers[-1] > 1
        )
    return total


if __name__ == '__main__':
    for m in range(31, 49):
        d = (2*m-1)//3
        numerator, denominator = higman_lower(d, m-d)
        count = fixed_derived_bound(m)
        allowance = 8 if m == 31 else 32
        if 2**allowance * count * denominator >= numerator:
            raise AssertionError(f'The fixed-derived case exceeded its allowance at m={m}')
        print(m, log2(numerator)-log2(count*denominator), flush=True)
