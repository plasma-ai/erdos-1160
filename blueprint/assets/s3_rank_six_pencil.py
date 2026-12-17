"""Bound second cohomology for a rank-six first commutator layer."""

from functools import cache
from math import comb

from rank_four_pencil_m28 import jacobi_graph_rank, projected_excess


@cache
def rank_six_excess(rank, derived, group_class):
    """Bound the contribution above the abelianization term after reduction modulo two."""
    candidates = [
        projected_excess(support, derived, group_class, jacobi_graph_rank(support, 6))
        for support in range(4, min(rank, 20) + 1)
    ]
    if rank >= 21 and (group_class > 3 or derived <= 12):
        candidates.append(projected_excess(21, derived, group_class, 120))
    if rank >= 22 and (group_class > 3 or derived <= 9):
        candidates.append(projected_excess(22, derived, group_class, 129))
    return max(candidates)


@cache
def rank_six_ceiling(n, rank, derived, group_class):
    """Bound dim H²(P,F₂) when c≥3 and d(γ₂(P)/γ₃(P))=6."""
    slack = n - rank - derived
    exponent = 1 + slack//2
    minimum = max(group_class + 4, (derived + exponent - 1)//exponent)
    excess = max(
        rank_six_excess(rank, reduced, group_class) + (slack-1)*(derived-reduced)
        for reduced in range(minimum, derived + 1)
    )
    return comb(rank + 1, 2) + comb(slack, 2) + excess


def common_support(dimension, support, intersection):
    projection = max(0, support - dimension - comb(dimension-intersection+1, 2))
    pure = max((projection + intersection - 1)//intersection,
               support - dimension*(dimension+1)//2)
    return max(2 if intersection == 1 else 3, projection + pure)


if __name__ == '__main__':
    for support in range(2, 21):
        for first in range(1, min(5, comb(support, 2)) + 1):
            if first*support - jacobi_graph_rank(support, first) > 20:
                raise AssertionError((support, first))
    for support in range(4, 21):
        for dimension in range(2, 5):
            intersection = dimension - 1
            for other in range(2, dimension*(dimension+3)//2 + 1):
                common = max(common_support(5, support, intersection),
                             common_support(dimension, other, intersection))
                if support + other - common > 20:
                    raise AssertionError((support, dimension, other))
        for other in range(4, support + 1):
            common = common_support(5, support, 4)
            union = support + other - common
            if union > 21 or union == 21 and (other != support or support < 18):
                raise AssertionError(('rank-five pair', support, other))
    for support in range(4, 15):
        if 2*support - common_support(4, support, 2) > 17:
            raise AssertionError(('rank-four pair spanning six', support))
        common = common_support(4, support, 3)
        if 2*support - common > 15 or 3*support - 2*common > 17:
            raise AssertionError(('rank-four overlap', support))
        if support + 9 - common_support(4, support, 2) > 15:
            raise AssertionError(('rank-four and rank-three overlap', support))
        if support + 5 - common_support(4, support, 1) > 15:
            raise AssertionError(('rank-four and rank-two overlap', support))
        for other in range(3, 10):
            common = max(common_support(4, support, 1), common_support(3, other, 1))
            if support + other - common > 20:
                raise AssertionError(('rank-four and rank-three spanning six', support, other))
    for support in range(3, 10):
        if support - common_support(3, support, 2) > 4:
            raise AssertionError(('one new form from a rank-three space', support))
    for rank in range(22, 29):
        print(rank, [rank_six_ceiling(rank+18, rank, 18, group_class) for group_class in range(3, 9)])
