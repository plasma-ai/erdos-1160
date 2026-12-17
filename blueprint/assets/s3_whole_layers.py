"""Count whole elementary lower central layers in the S3 recurrence."""

from functools import cache
from math import comb, log2
from unittest.mock import patch

from cohomology_12288 import gl, higman_lower
from elementary_central_burnside import gaussian
from s3_rank_three import extension_exponent as earlier_exponent, profiles, recurrence


ordinary_count = recurrence.count_extensions


@cache
def extension_exponent(n, d, k, group_class, first):
    upper = earlier_exponent(n, d, k, group_class, first)
    if n != d + k + 1 or group_class < 3:
        return upper
    dimension = comb(d + 1, 2)
    if first == 1:
        return min(upper, dimension + k)
    if first == 2:
        return min(upper, dimension + 4*k - 5)
    if first == 3:
        return min(upper, earlier_exponent(n-1, d, k, group_class, first))
    return upper


@cache
def class_two_count(d, a, j, k):
    f = d - 2*a
    fixed = f*(f+1)//2 + a*a
    moving = f*a + a*(a+1)//2
    kernels = sum(
        gaussian(fixed, k-2*t, 2) * gaussian(moving, t, 4)
        for t in range(min(k//2, moving)+1)
        if k-2*t <= fixed
    )
    return kernels * 2**((f+a+1)*k+f-j)


@cache
def layer_multiplier(width, trivial_exponent, moving_exponent):
    total = 0
    for moving in range(width//2+1):
        fixed = width-2*moving
        size = 2**(fixed*trivial_exponent + moving*moving_exponent)
        for reflection_rank in range(fixed//2+1):
            trivial = fixed-2*reflection_rank
            automorphisms = (
                gl(trivial) * gl(reflection_rank) * gl(moving)
                * 2**(reflection_rank**2+2*reflection_rank*trivial)
            )
            total += size // automorphisms
    return total


def simple_exponents(n, d, a, j, k, group_class, first):
    f = d-2*a
    fixed = f*(f+1)//2+a*a
    moving = f*a+a*(a+1)//2
    reflection_rank = j*(f-j)+comb(a, 2)
    exponent = extension_exponent(n, d, k, group_class, first)
    inflation_loss = n-d-k+first
    trivial_bound = max(0, exponent-max(0, 2*moving+reflection_rank-inflation_loss))
    moving_bound = max(0, exponent-max(0, fixed-inflation_loss))//2
    return trivial_bound+f-2*j+1, moving_bound


@cache
def count_profile(n, d, a, j, k, group_class, first, corank_one_base):
    ordinary = ordinary_count(n, d, a, j, k, group_class, first, corank_one_base)
    if group_class == 2 and n == d+k:
        return min(ordinary, class_two_count(d, a, j, k))
    if group_class < 2 or n > d+k+1:
        return ordinary

    old_class = group_class-1
    old_first = first if old_class >= 2 else 0
    total = 0
    for width in range(1, k-old_first+1):
        old_n, old_k = n-width, k-width
        if (old_class, old_first) not in profiles(old_n, d, old_k):
            continue
        old_count = count_profile(old_n, d, a, j, old_k, old_class, old_first,
                                  corank_one_base)
        if old_count:
            exponents = simple_exponents(old_n, d, a, j, old_k, old_class, old_first)
            total += old_count * layer_multiplier(width, *exponents)
    return min(ordinary, total)


def bounds(n):
    ordinary_count.cache_clear()
    count_profile.cache_clear()
    try:
        with patch.multiple(recurrence, extension_exponent=extension_exponent,
                            tighter_profiles=profiles, count_extensions=count_profile):
            return recurrence.bounds(n, corank_one_base=True)
    finally:
        ordinary_count.cache_clear()
        count_profile.cache_clear()


def main():
    ceilings = (725, 838, 960, 1093, 1239, 1400, 1575)
    for n, ceiling in enumerate(ceilings, start=21):
        m = n+3
        d = (2*m-1)//3
        numerator, denominator = higman_lower(d, m-d)
        total = sum(bounds(n).values())
        if not 2**(ceiling - 1) < total < 2**ceiling or 2**37 * denominator * total >= numerator:
            raise AssertionError(f'The whole-layer estimate exceeded its comparison bound at m={m}')
        print(f'm={m} upper exponent={log2(total):.9f} '
              f'lower exponent={log2(numerator)-log2(denominator):.9f} '
              f'ratio floor={numerator//(denominator*total)}', flush=True)


if __name__ == '__main__':
    main()
