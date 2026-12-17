"""Bound second cohomology for a rank-five first commutator layer."""

from functools import cache
from math import comb

from rank_four_pencil_m28 import jacobi_graph_rank, projected_excess


@cache
def rank_five_excess(rank, derived, group_class):
    """Bound the contribution above the abelianization term after reduction modulo two."""
    candidates = [
        projected_excess(support, derived, group_class, jacobi_graph_rank(support, 5))
        for support in range(4, min(rank, 15) + 1)
    ]
    if rank >= 16 and (group_class > 3 or derived <= 8):
        candidates.append(projected_excess(16, derived, group_class, 77))
    return max(candidates)


@cache
def rank_five_ceiling(n, rank, derived, group_class):
    """Bound dim H²(P,F₂) when c≥3 and d(γ₂(P)/γ₃(P))=5."""
    slack = n - rank - derived
    exponent = 1 + slack//2
    minimum = max(group_class + 3, (derived + exponent - 1)//exponent)
    excess = max(
        rank_five_excess(rank, reduced, group_class) + (slack-1)*(derived-reduced)
        for reduced in range(minimum, derived + 1)
    )
    return comb(rank + 1, 2) + comb(slack, 2) + excess


if __name__ == '__main__':
    for support in range(2, 12):
        for first in range(1, min(4, comb(support, 2)) + 1):
            kernel = first*support - jacobi_graph_rank(support, first)
            if kernel > 14:
                raise AssertionError((support, first, kernel))
    for rank in range(16, 22):
        print(rank, [rank_five_ceiling(rank+14, rank, 14, group_class) for group_class in range(3, 8)])
