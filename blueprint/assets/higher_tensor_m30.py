"""Bound central lifts using several independent simple commutators per weight."""

from functools import cache
from math import comb

from rank_four_pencil_m28 import extension_exponent as previous_exponent


def jacobi_graph_rank(dimension, first):
    complement_edges = comb(dimension, 2) - first
    complete = max(size for size in range(1, dimension + 1)
                   if comb(size, 2) <= complement_edges)
    extra = complement_edges - comb(complete, 2)
    return comb(dimension, 3) - comb(complete, 3) - comb(extra, 2)


def layer_loss(dimension, weight, layer_size, largest_exponent):
    layer_rank = (layer_size + largest_exponent - 1) // largest_exponent
    return sum(max(0, dimension - j * weight) for j in range(1, layer_rank + 1))


@cache
def higher_loss(dimension, current, group_class, derived_tail, largest_exponent):
    if current == group_class:
        return layer_loss(dimension, current, derived_tail, largest_exponent)
    return min(
        layer_loss(dimension, current, width, largest_exponent)
        + higher_loss(dimension, current + 1, group_class, derived_tail - width,
                      min(largest_exponent, width))
        for width in range(1, derived_tail - group_class + current + 1)
    )


@cache
def pencil_loss(dimension, support, weight, group_class, tail, largest_exponent, third_rank):
    upper_width = tail - group_class + weight
    if weight == 3:
        upper_width = min(upper_width, third_rank * largest_exponent)
    widths = (tail,) if weight == group_class and tail <= upper_width else range(1, upper_width + 1)
    if weight == group_class and tail > upper_width:
        return None
    losses = []
    for width in widths:
        layer_rank = (width + largest_exponent - 1) // largest_exponent
        loss = layer_rank * (dimension - support) + layer_loss(support, weight, width, largest_exponent)
        if weight == group_class:
            losses.append(loss)
        else:
            next_loss = pencil_loss(dimension, support, weight + 1, group_class, tail - width,
                                    min(largest_exponent, width), third_rank)
            if next_loss is not None:
                losses.append(loss + next_loss)
    return min(losses, default=None)


def rank_two_pencil_bound(rank, derived, group_class, multiplier, tail, largest_exponent):
    estimates = []
    for dimension in range(3, rank + 1):
        cases = [(3, 2 * dimension - 5, 5)]
        if dimension >= 4:
            cases.append((4, 2 * dimension - 4, 4))
        if dimension >= 5:
            cases.extend(((5, 2 * dimension - 1, 1), (2, 2 * dimension - 2, 2)))
        for support, second_loss, third_rank in cases:
            loss = pencil_loss(dimension, support, 3, group_class, tail, largest_exponent, third_rank)
            if loss is not None:
                estimates.append(multiplier + rank + derived * (dimension - 1) - second_loss - loss)
    return max(estimates, default=0)


def rank_four_pencil_bound(rank, derived, group_class):
    tail = derived - 4
    estimates = [
        derived * (support - 1) - jacobi_graph_rank(support, 4)
        - higher_loss(support, 3, group_class, tail, 1)
        for support in range(4, min(rank, 11) + 1)
    ]
    if rank >= 12:
        estimates.append(7 * derived - 23 - higher_loss(8, 3, group_class, tail, 1))
        for support in (9, *range(12, min(rank, 14) + 1)):
            loss = pencil_loss(support, support, 3, group_class, tail, 1, 1)
            if loss is not None:
                estimates.append(derived * (support - 1) - 4 * support + 1 - loss)
    return comb(rank + 1, 2) + max(estimates)


@cache
def extension_exponent(n, rank, derived, group_class, first, elementary=False):
    old = previous_exponent(n, rank, derived, group_class, first)
    if group_class < 3:
        return old
    excess = n - rank - derived
    largest_exponent = 1 if elementary else 1 + excess // 2
    multiplier = min((rank - 1) * (n - derived) // 2,
                     comb(rank, 2) + comb(excess, 2))
    first_order = min(largest_exponent * first, first + comb(excess, 2),
                      derived - group_class + 2)
    bound = max(
        multiplier + rank + derived * (dimension - 1)
        - jacobi_graph_rank(dimension, first)
        - higher_loss(dimension, 3, group_class, derived - first_order, largest_exponent)
        for dimension in range(2, rank + 1) if comb(dimension, 2) >= first
    )
    if excess >= 2 and first == 2:
        bound = min(bound, rank_two_pencil_bound(
            rank, derived, group_class, multiplier, derived - first_order, largest_exponent
        ))
    if excess <= 1 and first == 4:
        bound = min(bound, rank_four_pencil_bound(rank, derived, group_class))
    return min(old, bound)
