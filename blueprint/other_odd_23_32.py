"""Verify the composite exceptional orders in the ten finite intervals."""

from ast import literal_eval
from functools import partial
from pathlib import Path
from unittest.mock import patch

import mixed_screens
from mixed_finite import floor_log, higman

ROOT = Path(__file__).resolve().parent


def succeeds(a, h, lower_bits):
    goal = lower_bits - 2
    options, hall = mixed_screens.data(h)
    assert hall is not None
    for j, max_rank, quotient_bits in options:
        n = a - j
        for r in range(1, max_rank + 1) if j else (0,):
            census = quotient_bits
            if h == 27 and j == 4 and r >= 3:
                census = min(census, 3)
            cost = mixed_screens.lg(len(options)) + int(h == 27 and j == 4) + census
            relators = r * (2 * j + 1 - r) // 2
            if h in (9, 15):
                relators = min(relators, 3)
            basic = max(
                mixed_screens.rank(n, d)
                + min((n + h.bit_length()) * d, mixed_screens.ceildiv(hall * d, 64))
                + r * n * d
                + n * relators
                for d in range(n + 1)
            )
            if basic + mixed_screens.lg(n + 1) + cost <= goal:
                continue
            if not j or not mixed_screens.kernel_groups(a, h, j, r, n, hall, goal, cost):
                return False
    return True


def certified_allowance(a, h, limit):
    accepts = partial(succeeds, a, h)
    assert accepts(limit), (a, h, limit)
    low, high = 0, limit
    while low < high:
        mid = (low + high) // 2
        if accepts(mid):
            high = mid
        else:
            low = mid + 1
    assert accepts(low)
    return low


def main():
    rows = {
        (n, d): bits
        for n, d, bits in (
            map(int, row.split())
            for row in (ROOT / "other_odd_23_32_ranks.tsv").read_text().splitlines()
        )
    }
    assert all((n, d) in rows for n in range(1, 29) for d in range(1, n + 1))
    checked = 0
    with (
        patch.object(mixed_screens, "U", {}),
        patch.object(mixed_screens, "R", rows),
    ):
        for row in (ROOT / "mixed_finite.log").read_text().splitlines():
            m = int(row.split()[0])
            if not 23 <= m <= 32:
                continue
            limit = floor_log(higman(m))
            cases = [
                (a, h)
                for a, h in literal_eval(row[row.index("["):])
                if h in (9, 15, 21, 25, 27)
            ]
            for a, h in cases:
                assert a == m - h.bit_length()
                exponent = certified_allowance(a, h, limit)
                assert exponent <= limit - 20
                print(m, a, h, limit, exponent)
                checked += 1
    assert checked == 42


if __name__ == "__main__":
    main()
