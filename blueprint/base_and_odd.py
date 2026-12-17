"""Check the low exponents and the finite odd-order sums."""

from array import array
from fractions import Fraction
from math import comb
from pathlib import Path
import sys

assets = (
    Path(__file__).resolve().parent / "assets"
)
sys.path.insert(0, str(assets))
from horn_counts import horn_counts
from cohomology_12288 import higman_lower


def main():
    rows = horn_counts()
    for m in range(1, 11):
        g = [sum(row[:2]) for row in rows[: 2**m]]
        assert all(min(row[:2]) >= 0 for row in rows[: 2**m])
        print("exact", m, max(g[:-1]), g[-1])
    counts = rows[:2047]
    assert all(min(row[:2]) >= 0 for row in counts)
    upper = sum(sum(row[:2]) for row in counts)
    numerator, denominator = higman_lower(7, 4)
    assert upper * denominator < numerator
    print("cumulative", 11, upper, (numerator + denominator - 1) // denominator)

    limit = 1 << 20
    spf = array("I", [0]) * (limit // 2)
    for p in range(3, 1 + int(limit**0.5), 2):
        if spf[p // 2]:
            continue
        for n in range(p * p, limit, 2 * p):
            if not spf[n // 2]:
                spf[n // 2] = p
    values = [0] * (limit // 2)
    values[0] = 1
    total = 1
    print("odd", 0, 1, 1)
    print("odd", 1, 1, 1)
    for n in range(3, limit, 2):
        data = rows[n - 1][:2] if n <= len(rows) else (-1, -1)
        if min(data) >= 0:
            value = sum(data)
        else:
            factors = []
            x = n
            while x > 1:
                p = spf[x // 2] or x
                e = 0
                while x % p == 0:
                    x //= p
                    e += 1
                factors.append((p, e))
            if len(factors) == 1:
                p, e = factors[0]
                value = min(
                    sum(p ** (e * d * (e - d) // 2) for d in range(1, e + 1)),
                    values[(n // p) // 2] * p ** comb(e, 2),
                )
            else:
                value = 0
                for p, e in factors:
                    h = n // p**e
                    for w in range(1, min(e, h) + 1):
                        q = n // p**w
                        value += (
                            values[q // 2] * (h // w) * p ** (w * comb(e - w + 1, 2))
                        )
        values[n // 2] = value
        total += value
        if (n + 1) & n == 0:
            m = (n + 1).bit_length() - 1
            if m <= 10:
                lower = sum(rows[n][:2])
            else:
                L = max(
                    Fraction(*higman_lower(d, m - d))
                    for d in range(1, m)
                    if comb(d + 1, 2) >= m - d
                )
                lower = -(-L.numerator // L.denominator)
            print("odd", m, total, lower)
            assert total <= lower and (m <= 2 or total < lower)


if __name__ == "__main__":
    main()
