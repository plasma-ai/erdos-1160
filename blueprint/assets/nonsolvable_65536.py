"""Bounds from the radical-free quotients and elementary abelian extensions."""

from collections import defaultdict
from functools import cache
from itertools import combinations_with_replacement
from math import log2

from minimal_normal_65536 import factors, normal_kernel_bounds, rows
from other_32768 import nonsolvable_bound as old_nonsolvable
from other_32768 import simple_extension
from simple_orders import simple_orders


SIMPLE = tuple(row for row in simple_orders() if row[0] < 2**16)
LIMIT = 65535


def radical_free_counts():
    socles = list(SIMPLE)
    for i,j in combinations_with_replacement(range(len(SIMPLE)),2):
        order_i,outer_i = SIMPLE[i]
        order_j,outer_j = SIMPLE[j]
        if order_i*order_j <= LIMIT:
            socles.append((order_i*order_j,outer_i*outer_j*(2 if i==j else 1)))
    counts = defaultdict(int)
    for order,outer in socles:
        for index in range(1,min(outer,LIMIT//order)+1):
            if outer%index == 0:
                counts[order*index] += outer**sum(factors(index).values())
    return counts


RADICAL_FREE = radical_free_counts()


@cache
def nonsolvable_bound(order):
    if order <= len(rows) and rows[order - 1][0] >= 0:
        return rows[order - 1][0]
    if order in (23040,30720):
        return old_nonsolvable(order)
    if order == 61440:
        return simple_extension(order//60,3,2)+simple_extension(order//120,5,4)
    return RADICAL_FREE.get(order,0) + sum(normal_kernel_bounds(order,nonsolvable_bound))


if __name__ == '__main__':
    values = sorted(((nonsolvable_bound(n),n) for n in range(32769,LIMIT+1)),reverse=True)
    print('Largest nonsolvable estimates',[(n,round(log2(c),4)) for c,n in values[:12]])
    print('New estimates beyond Horn',sum(c>0 for c,n in values if n>len(rows)))
    print('Cases above 2^186',[(n,round(log2(c),4)) for c,n in values if c>2**186])
    assert values[0][0] < 2**195
