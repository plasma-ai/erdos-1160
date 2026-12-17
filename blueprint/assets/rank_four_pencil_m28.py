"""Bound central extensions when the first commutator layer has rank four."""

from functools import cache
from math import comb

from normal_middle_ranks_m26 import lift_exponent as previous_exponent


def jacobi_graph_rank(support, first=4):
    gap = comb(support, 2) - first
    complete = max(size for size in range(1, support + 1) if comb(size, 2) <= gap)
    extra = gap - comb(complete, 2)
    return comb(support, 3) - comb(complete, 3) - comb(extra, 2)


def projected_excess(support, derived, group_class, jacobi_rank):
    higher = sum(max(0, support - weight) for weight in range(3, group_class + 1))
    return derived * (support - 1) - jacobi_rank - higher


@cache
def extension_exponent(n, rank, derived, group_class, first):
    previous = previous_exponent(n, rank, derived, group_class, first)
    if n - rank - derived not in (0, 1) or group_class < 3 or first != 4:
        return previous
    candidates = [
        projected_excess(support, derived, group_class, jacobi_graph_rank(support))
        for support in range(4, min(rank, 11) + 1)
    ]
    if rank >= 12:
        candidates.append(7 * derived - 23)
        if group_class > 3 or derived == 5:
            candidates.append(8 * derived - 35)
            candidates.extend(
                projected_excess(support, derived, group_class, 4 * support - 1)
                for support in range(12, min(rank, 14) + 1)
            )
    return min(previous, comb(rank + 1, 2) + max(candidates))


if __name__ == '__main__':
    cases = ((12, 3, 140), (12, 4, 133), (13, 3, 153), (13, 4, 146))
    for rank, group_class, ceiling in cases:
        for excess in (0, 1):
            profile = rank + 10 + excess, rank, 10, group_class, 4
            improved = extension_exponent(*profile)
            if improved > ceiling:
                raise AssertionError('The rank-four cohomology bound exceeded its comparison')
            print(rank, group_class, excess, previous_exponent(*profile), improved)
