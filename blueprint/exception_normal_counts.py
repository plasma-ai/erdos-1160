"""Certify the absolute error in the relative normal Sylow comparison at odd part three."""

from functools import cache
from math import comb, prod
from pathlib import Path
import sys

assets = Path(__file__).resolve().parent / "assets"
sys.path.insert(0, str(assets))
from cohomology_12288 import RANK_COUNTS_1024, gl, higman_lower, order_three_actions
from elementary_central_burnside import partitions
from main_order_49152 import tighter_profiles
from tensor_kernel_bounds import tensor_extension_exponent
from transition_orbits import gaussian, orbits


@cache
def abelian_types(n, rank=0):
    return tuple(t for t in partitions(n) if not rank or len(t) == rank)


@cache
def automorphisms(t):
    order = 1 << sum(min(x, y) for x in t for y in t)
    for exponent in set(t):
        rank = t.count(exponent)
        order = (order >> (rank * rank)) * gl(rank)
    return order


@cache
def class_two(a, b):
    rank = len(a)
    powers = sum(min(x, z) for x in a for z in b)
    commutators = sum(min(x, y, z) for i, x in enumerate(a) for y in a[:i] for z in b)
    count = (1 << (powers + commutators)) // automorphisms(b)
    if b[-1] == 1:
        fixed = sum(x >= 2 for x in a)
        count = min(count, orbits(rank, fixed, 0, len(b)))
    return count


@cache
def groups(a, k, c, v):
    d = len(a)
    n = sum(a) + k
    if c == 1:
        return 1
    if c == 2:
        return sum(class_two(a, b) for b in abelian_types(k, v) if b[-1] <= a[-2])
    result = 0
    for width in range(1, k - v + 1):
        if (c - 1, v) not in tighter_profiles(n - width, d, k - width):
            continue
        seeds = groups(a, k - width, c - 1, v)
        cohom = tensor_extension_exponent(n - width, d, k - width, c - 1, v)
        for b in abelian_types(width):
            if b[-1] > a[-2]:
                continue
            lifts = (1 << (width * cohom)) // automorphisms(b)
            if b[-1] == 1:
                lifts = min(lifts, gaussian(cohom, width))
            if a[-2] == 1:
                lifts >>= max(0, d - 1 - v)
            result += seeds * lifts
    return result


@cache
def central_quotient(a, k, c, v, z):
    d = len(a)
    n = sum(a) + k - z
    total = 0
    for cls, first in tighter_profiles(n, d, k - z):
        if c - 1 <= cls <= c and first <= v <= first + z:
            cohom = tensor_extension_exponent(n, d, k - z, cls, first)
            total += groups(a, k - z, cls, first) * gaussian(cohom, z)
    return total


@cache
def parabolic(d, j):
    if 0 < j < d:
        actions = 3 + (j // 2 + 1) * ((d - j) // 2 + 1)
    else:
        actions = d // 2 + 3
    return (gl(d) // gaussian(d, j)) * actions


@cache
def stabilizer(j, r):
    symplectic = (1 << (r*r)) * prod((1 << (2*i)) - 1 for i in range(1, r + 1))
    return gl(j - 2*r) * symplectic << (2*r*(j - 2*r))


@cache
def weighted_stabilizer(d, v, powers):
    actions = (1 << d) + order_three_actions(d)
    costs = []
    for r in range(1, d // 2 + 1):
        for j in range(2*r, min(d, 2*r*v) + 1):
            if v > comb(j, 2):
                continue
            if r == 1 and v >= 2 and j != v + 1 and not (j == 3 and v <= 3):
                continue
            ambient = gl(d) // (gaussian(d, j) * gl(j))
            marked = ambient * stabilizer(j, r) * ((1 << v) - 1) * actions
            costs.append(min(marked, parabolic(d, j), parabolic(d, powers)))
    return max(costs, default=0)


@cache
def first_bad_center(d, k, c, v, excess, powers):
    w = k + excess
    u = min(w, v + powers)
    denominator = gaussian(comb(d + 1, 2) - u, 2)
    cost = weighted_stabilizer(d, v, powers)
    for z in range(1, w - c + 3):
        if 4 * cost * gaussian(z + 2, 2) > denominator:
            return z
    return None


def absolute_residual(n):
    # The rank-one group is cyclic. Count all abelian types absolutely.
    total = 2 + order_three_actions(1)
    for d in range(2, n + 1):
        rank_total = len(abelian_types(n, d))
        for k in range(1, n - d + 1):
            for a in abelian_types(n - k, d):
                powers = sum(x >= 2 for x in a)
                for c, v in tighter_profiles(n, d, k):
                    threshold = first_bad_center(d, k, c, v, n-d-k, powers)
                    if threshold is None:
                        continue
                    z = max(0, threshold - powers)
                    if z > k:
                        continue
                    count = groups(a, k, c, v)
                    if z:
                        count = min(count, central_quotient(a, k, c, v, z))
                    rank_total += count
        total += rank_total * ((1 << d) + order_three_actions(d))
    return total


def check_small():
    assert RANK_COUNTS_1024[0] == 1
    for d, known in enumerate(RANK_COUNTS_1024[1:], start=2):
        total = len(abelian_types(10, d))
        for k in range(1, 11 - d):
            for a in abelian_types(10 - k, d):
                total += sum(groups(a, k, c, v) for c, v in tighter_profiles(10, d, k))
        assert total >= known, (d, total, known)


if __name__ == '__main__':
    check_small()
    print('All ten rank counts at order 1024 meet their lower checks. Rank one is exact.', flush=True)
    for m in (map(int, sys.argv[1:]) if len(sys.argv) > 1 else range(23, 29)):
        d = (2*m-1)//3
        numerator, denominator = higman_lower(d, m-d)
        residual = absolute_residual(m-2)
        assert 16*denominator*residual < numerator
        print(m, (residual-1).bit_length(), 'exact absolute residual bound', residual, flush=True)
