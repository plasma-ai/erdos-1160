"""Bound involutions in a 2-Sylow of an abelian 2-group's automorphism group."""

from functools import cache


@cache
def typed_flag_bound(partition, cutoff):
    """Track the action on the elements of order at most two along an invariant flag."""
    levels = [
        (exponent, level)
        for level in range(max(partition), 0, -1)
        for exponent in partition
        if exponent >= level
    ]
    new_factor = [exponent == level for exponent, level in levels]
    ranks = [sum(new_factor[:j]) for j in range(len(levels) + 1)]

    @cache
    def continuations(j, t, r):
        if t > cutoff:
            return 0
        if j == len(levels):
            return 1
        allowed = 1 << min(ranks[j] - r, j - t)
        retain = min(allowed, 1 << t)
        if not new_factor[j]:
            same = continuations(j + 1, t, r)
            larger = continuations(j + 1, t + 1, r)
            return allowed * larger + retain * max(0, same - larger)
        unchanged = 1 << r
        same = continuations(j + 1, t, r)
        both = continuations(j + 1, t + 1, r + 1) if allowed > unchanged else 0
        middle = continuations(j + 1, t, r + 1) if retain > unchanged else 0
        return (
            unchanged * same
            + (allowed - unchanged) * both
            + (retain - unchanged) * max(0, middle - both)
        )

    return continuations(0, 0, 0)
