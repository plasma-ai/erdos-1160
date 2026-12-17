"""Bound p-group kernels using the abelianization layers in the tensor factors."""

from functools import cache
from math import log2

from cohomology_12288 import (
    P_CLASS_TWO_1024, RANK_COUNTS_1024, abelian_count, binomial, profiles,
)


@cache
def tensor_extension_exponent(n, d, k, c, first):
    if k == 0:
        return binomial(d + 1, 2)
    slack = n - d - k
    multiplier = min((d - 1) * (n - k) // 2, binomial(d, 2) + binomial(slack, 2))
    result = []
    for delta in range(2, d + 1):
        gap = binomial(delta, 2) - first
        if gap < 0:
            continue
        r = max(i for i in range(1, delta + 1) if binomial(i, 2) <= gap)
        t = gap - binomial(r, 2)
        tensor = k * delta
        if c == 2:
            tensor = min(tensor, first * delta + slack * (k - first))
        exponent = multiplier + tensor - k + d
        exponent -= binomial(delta, 3) - binomial(r, 3) - binomial(t, 2)
        exponent -= sum(max(0, delta - i) for i in range(3, c + 1))
        result.append(exponent)
    assert result
    return max(result)


@cache
def descendant_exponent(n, d, k, c, first, steps):
    if steps == 0:
        return 0
    next_exponents = [
        descendant_exponent(n + 1, d, k + 1, next_class, next_first, steps - 1)
        for next_class, next_first in profiles(n + 1, d, k + 1)
        if c <= next_class <= c + 1
        and first <= next_first <= first + (next_class == 2)
    ]
    if not next_exponents:
        return 0
    return tensor_extension_exponent(n,d,k,c,first) + max(next_exponents)


@cache
def kernel_bound(n,d):
    if d == 1 or d == n:
        return 1
    if d == n-1:
        return (d//2 + 1)*2**d
    total = sum(abelian_count(j,d)*2**descendant_exponent(j,d,0,1,0,n-j)
                for j in range(max(10,d),n+1))
    if d <= 10:
        category_counts = (P_CLASS_TWO_1024[d-1], RANK_COUNTS_1024[d-1]-P_CLASS_TWO_1024[d-1])
        for elementary,count in zip((True,False),category_counts,strict=True):
            choices = [
                descendant_exponent(10,d,k,c,first,n-10)
                for k in range(1,11-d)
                for c,first in profiles(10,d,k,elementary)
            ]
            if choices:
                total += count * 2**max(choices)
    return total


if __name__ == '__main__':
    for n in (12,13,14):
        print(n,[(d,round(log2(kernel_bound(n,d)),4)) for d in range(1,n+1)])
