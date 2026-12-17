"""Check the neither-normal Sylow counts for comparison exponents 29 through 32."""

from functools import cache
from math import comb
from pathlib import Path
import sys
from unittest.mock import patch

assets = (
    Path(__file__).resolve().parent / "assets"
)
sys.path.insert(0, str(assets))

from cohomology_12288 import higman_lower, order_three_actions
from s3_kernel_16384 import baseline_inversions
from tensor_kernel_bounds import tensor_extension_exponent
import s3_early_bridge as layer


@cache
def cohomology_bound(n, d, k, group_class, first):
    ordinary = tensor_extension_exponent(n, d, k, group_class, first)
    if first > 3 or group_class <= 2:
        return ordinary
    excess = n - d - k
    layer_limit = 1 + excess // 2
    least = max(first + group_class - 2, (k + layer_limit - 1) // layer_limit)
    best = 0
    for r in range(least, k + 1):
        if first == 1:
            cost = r
        elif first == 2:
            cost = 4 * r - 5
        else:
            costs = [
                r * (h - 1)
                - max(1, 3 * h - 9)
                - sum(max(0, h - i) for i in range(3, group_class + 1))
                for h in range(3, min(d, 9) + 1)
            ]
            if d >= 10:
                costs.append(4 * r - 6)
            cost = max(costs)
        best = max(best, cost + (excess - 1) * (k - r))
    return min(ordinary, comb(d + 1, 2) + comb(excess, 2) + best)


def rank_seed(n, d):
    elementary = 1 << (n * d * (n - d) // 2)
    if n == d + 1:
        return min(elementary, (d // 2 + 1) << d)
    return elementary


def direct(n, d):
    marked = sum(
        baseline_inversions(n, d, a, j)
        for a in range(1, d // 2 + 1)
        for j in range((d - 2 * a) // 2 + 1)
    )
    return rank_seed(n, d) * order_three_actions(d) * marked


def main():
    orders = range(26, 30)
    powers = {n: (1442, 1611, 1792, 1982)[n - 26] for n in orders}
    totals = dict.fromkeys(orders, 0)
    recurrence = layer.whole.recurrence
    with (
        patch.object(layer, "extension_exponent", cohomology_bound),
        patch.object(recurrence, "count_by_rank", rank_seed),
        patch.object(recurrence, "P_CLASS_TWO_1024", (0,) * 10),
    ):
        for d in range(2, max(orders) + 1):
            eligible = [n for n in orders if n >= d]
            bounds = {n: direct(n, d) for n in eligible}
            # A rank already using less than 1/2048 of the target needs no refinement.
            expensive = [n for n in eligible if bounds[n] >= 1 << (powers[n] - 11)]
            if expensive:
                refined = layer.rank_range(expensive, (d,))
                for n in expensive:
                    bounds[n] = min(bounds[n], refined[n][d])
            for n, bound in bounds.items():
                totals[n] += bound
            print("rank", d, *(bounds[n].bit_length() for n in eligible), flush=True)
    for n in orders:
        m = n + 3
        d = (2 * m - 1) // 3
        numerator, denominator = higman_lower(d, m - d)
        assert numerator > denominator << powers[n]
        assert 8 * totals[n] * denominator < numerator
        assert totals[n] < 1 << (1392, 1592, 1753, 1956)[m - 29]
        print("comparison", m, totals[n].bit_length(), powers[n], flush=True)


if __name__ == "__main__":
    main()
