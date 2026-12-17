"""Check the four cofactor-three comparisons and the two separate order bounds."""

from functools import cache
from pathlib import Path
import sys

from exceptions_19_22_rank import kernels as lower_central_kernels
from small_cases_involutions import typed_flag_bound

assets = (
    Path(__file__).resolve().parent / "assets"
)
sys.path.insert(0, str(assets))

import high_rank_32768
import high_rank_65536
import rank_seven_16384
import rank_seven_32768
from cohomology_12288 import higman_lower, order_three_actions
from corank_four_bounds import upper_rank_nine, upper_rank_ten
from elementary_central_burnside import partitions
from main_order_49152 import low_rank_bound, upper_rank_eight, ranks_nine_to_eleven
from minimal_normal_65536 import extension_factor, factors
from radical_tensor_32768 import rank_bound
from rank_six_65536 import bound as rank_six
from s3_kernel_16384 import bounds as s3_bounds
from tensor_kernel_bounds import kernel_bound
from upper_half_65536 import old_order_bound


def replace_involution_tables():
    assert max(typed_flag_bound(p, 6) for p in partitions(6)) == 1952
    assert max(typed_flag_bound(p, 7) for p in partitions(7)) == 28800
    caps = tuple(("".join(map(str, p)), typed_flag_bound(p, 7)) for p in partitions(7))
    rank_seven_16384.ABELIAN_INVOLUTIONS = caps
    high_rank_32768.INVOLUTIONS_AT_128.update(caps)
    for p in partitions(8):
        rank_seven_32768.INVOLUTIONS["".join(map(str, p))] = (
            typed_flag_bound(p, 8),
            typed_flag_bound(p, 2),
        )
    high_rank_65536.bounds.cache_clear()
    binary_ranks.cache_clear()


def weighted(ranks):
    return sum(
        value * ((1 << d) + order_three_actions(d)) for d, value in ranks.items()
    )


@cache
def binary_ranks(n):
    if n == 0:
        return {0: 1}
    if n <= 10:
        from mixed_16384 import count_by_rank

        return {d: count_by_rank(n, d) for d in range(1, n + 1)}
    if n <= 12:
        return {d: kernel_bound(n, d) for d in range(1, n + 1)}
    if n == 13:
        ranks = {d: kernel_bound(n, d) for d in range(1, n + 1)}
        ranks[9] = min(ranks[9], upper_rank_nine())
        ranks[10] = min(ranks[10], upper_rank_ten())
    elif n == 14:
        ranks = {
            d: (low_rank_bound(n, d) if 2 <= d <= 6 else kernel_bound(n, d))
            for d in range(1, n + 1)
        }
        ranks.update(ranks_nine_to_eleven())
        ranks.update({7: rank_seven_16384.bound(), 8: upper_rank_eight()})
    elif n == 15:
        ranks = high_rank_32768.bounds()
        ranks.update({d: low_rank_bound(n, d) for d in range(2, 6)})
        ranks.update({6: rank_bound(n, 6), 7: rank_seven_32768.bound()})
        ranks.update({d: kernel_bound(n, d) for d in (1, 13, 14, 15)})
    else:
        ranks = high_rank_65536.bounds()
        ranks.update({d: low_rank_bound(n, d) for d in range(2, 6)})
        ranks.update({1: 1, 6: rank_six(), 7: lower_central_kernels(16, 7)})
    assert set(ranks) == set(range(1, n + 1))
    return ranks


def normal_count(n):
    return weighted(binary_ranks(n))


def main():
    replace_involution_tables()
    for n, d, w, ratio_cap in (
        (13, 9, 6, 2535),
        (14, 10, 6, 4510),
        (15, 11, 6, 3009),
        (16, 11, 7, 2273),
    ):
        normal = normal_count(n)
        neither = sum(s3_bounds(n - 1).values())
        upper = normal + neither
        num, den = higman_lower(d, w)
        assert upper * den < num
        assert 10_000 * upper * den <= ratio_cap * num
        print(
            "cofactor three",
            n,
            "upper",
            upper,
            "neither normal",
            neither,
            "upper/H <=",
            (10_000 * upper * den + num - 1) // num,
            "/10000",
        )
    order = 46080
    value = sum(
        old_order_bound(order // p**w) * extension_factor(order // p**w, p, w)
        for p, exponent in factors(order).items()
        for w in range(1, exponent + 1)
    )
    assert value < 2**196
    print("order 46080 upper", value)
    value = 20 * 2**46 * 3**125 + 9 * 2**23 * 3**144
    assert value < 2**255
    print("order 236196 upper", value)


if __name__ == "__main__":
    main()
