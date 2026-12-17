"""Bound neither-normal Sylow groups through full S3-equivariant layers."""

from functools import cache
from math import comb, log2
from unittest.mock import patch

from cohomology_12288 import gl, higman_lower
from elementary_central_burnside import gaussian, partitions
from rank_four_pencil_m28 import (
    extension_exponent as rank_four_exponent, jacobi_graph_rank, projected_excess,
)
from s3_rank_three import rank_three_excess
from s3_rank_five_pencil import rank_five_ceiling
from s3_rank_six_pencil import rank_six_ceiling
import s3_whole_layers as whole


whole_extension_exponent = whole.extension_exponent


def choose(dimension, width, field=2):
    return gaussian(dimension, width, field) if 0 <= width <= dimension else 0


@cache
def bounded_partitions(width, largest, minimum=1):
    if not width:
        return ((),)
    return tuple(
        (piece, *tail)
        for piece in range(minimum, min(width, largest) + 1)
        for tail in bounded_partitions(width-piece, largest, piece)
    )


@cache
def reduced_excess(d, reduced, group_class, first):
    if first == 1:
        return reduced
    if first == 2:
        return 4*reduced - 5
    if first == 3:
        return rank_three_excess(d, reduced, group_class)
    candidates = [
        projected_excess(support, reduced, group_class, jacobi_graph_rank(support))
        for support in range(4, min(d, 11) + 1)
    ]
    if d >= 12:
        candidates.append(7*reduced-23)
        if group_class > 3 or reduced == 5:
            candidates.append(8*reduced-35)
            candidates.extend(
                projected_excess(support, reduced, group_class, 4*support-1)
                for support in range(12, min(d, 14) + 1)
            )
    return max(candidates)


@cache
def extension_exponent(n, d, k, group_class, first):
    value = min(
        whole_extension_exponent(n, d, k, group_class, first),
        rank_four_exponent(n, d, k, group_class, first),
    )
    slack = n - d - k
    if slack >= 2 and group_class >= 3 and first <= 4:
        exponent = 1 + slack//2
        start = max(first + group_class - 2, (k + exponent - 1)//exponent)
        refined = max(
            reduced_excess(d, reduced, group_class, first) + (slack-1)*(k-reduced)
            for reduced in range(start, k+1)
        )
        value = min(value, comb(d + 1, 2) + comb(slack, 2) + refined)
    if group_class >= 3 and first == 5:
        value = min(value, rank_five_ceiling(n, d, k, group_class))
    if group_class >= 3 and first == 6:
        value = min(value, rank_six_ceiling(n, d, k, group_class))
    return value


@cache
def invariant_subspaces(dimension, reflection_rank, width, own_rank):
    return (
        choose(reflection_rank, own_rank)
        * choose(dimension - reflection_rank - own_rank, width - 2*own_rank)
        * 2**max(0, own_rank*(dimension - reflection_rank - width + own_rank))
    )


@cache
def class_two_counts(d, a, j, k):
    f = d - 2*a
    fixed = f*(f+1)//2 + a*a
    moving = f*a + a*(a+1)//2
    reflection = j*(f-j) + comb(a, 2)
    kernels = [0, 0]
    for b in range(min(k//2, moving) + 1):
        width = k - 2*b
        kernels[bool(b)] += choose(moving, b) * sum(
            invariant_subspaces(fixed, reflection, width, rank)
            for rank in range(min(width//2, reflection) + 1)
        )
    return tuple(value * 2**((f+a+1)*k+f-j) for value in kernels)


def class_two_count(d, a, j, k):
    return sum(class_two_counts(d, a, j, k))


@cache
def flag_count(dimension, partition):
    total = 1
    previous = dimension
    for exponent in sorted(set(partition), reverse=True):
        width = previous - partition.count(exponent)
        if width:
            total *= choose(previous, width)
        previous = width
    return total


@cache
def abelian_seed(d, a, j, slack):
    f = d - 2*a
    if slack == 0:
        return 2**(f-j)
    if slack == 1:
        return (2**(f-j)-1)*2**(2*f-j+1)
    flags = sum(
        flag_count(d, (0,)*(d-len(partition)) + partition)
        for partition in partitions(slack) if len(partition) <= d
    )
    return flags * 2**(d*slack+f-j+slack)


@cache
def module_automorphisms(fixed, moving, reflection):
    trivial = fixed - 2*reflection
    return (
        gl(trivial) * gl(reflection) * gl(moving)
        * 2**(reflection**2 + 2*reflection*trivial)
    )


@cache
def relative_dimensions(n, d, a, j, k, group_class, first):
    f = d - 2*a
    dim_fixed = f*(f+1)//2 + a*a
    dim_moving = f*a + a*(a+1)//2
    reflection_rank = j*(f-j) + comb(a, 2)
    exponent = extension_exponent(n, d, k, group_class, first)
    loss = n - d - k + first
    points = []
    for b in range(min(dim_moving, loss//2) + 1):
        fixed_loss = loss - 2*b
        minimum_reflection = max(0, reflection_rank - fixed_loss)
        minimum_fixed = max(0, dim_fixed - fixed_loss, 2*minimum_reflection)
        minimum_moving = dim_moving - b
        if minimum_fixed + 2*minimum_moving <= exponent:
            maximum_fixed = exponent - 2*minimum_moving
            maximum_moving = (exponent - minimum_fixed)//2
            points.append((maximum_fixed, minimum_moving, minimum_reflection))
            points.append((exponent - 2*maximum_moving, maximum_moving, minimum_reflection))
    return (f-2*j+1, points)


@cache
def module_exponent(n, d, a, j, k, group_class, first, fixed, moving, reflection):
    fiber, points = relative_dimensions(n, d, a, j, k, group_class, first)
    trivial = fixed - 2*reflection
    return max((
        (fixed-reflection)*h0 + moving*h1 + trivial*(fiber-rank)
        for h0, h1, rank in points
    ), default=-1)


@cache
def layer_multipliers(n, d, a, j, k, group_class, first, width, rank_limit):
    slack = n-d-k
    profile = n, d, a, j, k, group_class, first
    simple_fixed = module_exponent(*profile, 1, 0, 0)
    simple_moving = module_exponent(*profile, 0, 1, 0)
    if simple_fixed < 0:
        return 0, 0
    remainder_exponent = max(simple_fixed, (simple_moving+1)//2)
    total = [0, 0]
    for partition in bounded_partitions(width, 1+slack//2):
        rank = len(partition)
        if rank_limit and rank_limit != rank:
            continue
        excess = width-rank
        lifts = flag_count(rank, partition) * 2**(rank*excess)
        for moving in range(rank//2+1):
            fixed = rank-2*moving
            for reflection in range(fixed//2+1):
                exponent = module_exponent(*profile, fixed, moving, reflection)
                types = module_automorphisms(fixed, moving, reflection)
                total[bool(moving)] += (lifts << (exponent+excess*remainder_exponent)) // types
    return tuple(total)


def layer_multiplier(n, d, a, j, k, group_class, first, width, rank_limit):
    return sum(layer_multipliers(n, d, a, j, k, group_class, first, width, rank_limit))


@cache
def count(n, d, a, j, k, group_class, first, corank_one_base):
    if k == 0:
        return abelian_seed(d, a, j, n-d)
    ordinary = whole.ordinary_count(n, d, a, j, k, group_class, first, corank_one_base)
    if group_class == 2 and n == d+k:
        return min(ordinary, class_two_count(d, a, j, k))
    if n > d+k+5:
        return ordinary

    old_class = group_class-1
    old_first = first if old_class >= 2 else 0
    total = 0
    for width in range(1, k-old_first+1):
        old_n, old_k = n-width, k-width
        if (old_class, old_first) not in whole.profiles(old_n, d, old_k):
            continue
        old = count(old_n, d, a, j, old_k, old_class, old_first, corank_one_base)
        if old:
            total += old * layer_multiplier(
                old_n, d, a, j, old_k, old_class, old_first, width,
                first if group_class == 2 else 0,
            )
    return min(ordinary, total)


def rank_bound(n, d):
    return sum(
        count(n, d, a, j, k, group_class, first, True)
        for a in range(1, d//2 + 1)
        for j in range((d - 2*a)//2 + 1)
        for k in range(n-d+1)
        for group_class, first in whole.profiles(n, d, k)
    )


def rank_range(n_values, d_values, on_rank=None):
    by_order = {n: {} for n in n_values}
    for d in d_values:
        for operation in (count, whole.ordinary_count, layer_multipliers,
                          module_exponent, relative_dimensions):
            operation.cache_clear()
        with patch.multiple(whole.recurrence, extension_exponent=extension_exponent,
                            tighter_profiles=whole.profiles, count_extensions=count):
            for n in by_order:
                if d <= n:
                    by_order[n][d] = rank_bound(n, d)
        if on_rank:
            on_rank(d, by_order)
    return by_order


def bounds(n):
    return rank_range((n,), range(2, n+1))[n]


def main():
    from sys import argv

    start = int(argv[1]) if len(argv) > 1 else 30
    end = int(argv[2]) if len(argv) > 2 else start
    low_rank = int(argv[3]) if len(argv) > 3 else 2
    high_rank = int(argv[4]) if len(argv) > 4 else end-3

    def report_rank(rank, partial):
        print('rank', rank, [(n+3, round(log2(rows[rank]), 6))
              for n, rows in partial.items() if rows.get(rank)], flush=True)

    for n, by_rank in rank_range(range(start-3, end-2), range(low_rank, high_rank+1), report_rank).items():
        m = n + 3
        balanced = (2*m-1)//3
        numerator, denominator = higman_lower(balanced, m-balanced)
        total = sum(by_rank.values())
        ratio = log2(total*denominator)-log2(numerator)
        print(m, round(log2(total), 9), round(ratio, 9),
              sorted(((round(log2(number), 3), rank) for rank, number in by_rank.items() if number),
                     reverse=True)[:5], flush=True)


if __name__ == '__main__':
    main()
