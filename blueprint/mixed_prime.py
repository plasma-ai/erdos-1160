"""Compare prime cofactors using unconditional lower central layer counts."""

from functools import cache
from math import prod
from pathlib import Path

from mixed_finite import floor_log, gaussian, higman


def prime_part(n, p):
    out = 1
    while n % p == 0:
        out *= p
        n //= p
    return out


@cache
def gl(d):
    return prod(2**d - 2**i for i in range(d))


@cache
def involutions(d):
    return sum(
        gaussian(d, i, 2) * gaussian(d - i, i, 2) * gl(i) for i in range(d // 2 + 1)
    )


@cache
def rank_table():
    data = Path(__file__).with_name("other_odd_23_32_ranks.tsv")
    rows = {}
    for line in data.read_text().splitlines():
        u, d, exponent = map(int, line.split())
        rows[u, d] = min(exponent, u * d * (u - d) // 2)
    assert all((u, d) in rows for u in range(10, 30) for d in range(1, u + 1))
    return rows


def rank_bound(u, d):
    return 1 << rank_table()[u, d]


def kernel_weight(q, J, u, d):
    f = 1
    while pow(2, f, q) != 1:
        f += 1
    candidates = []
    for t in range(1, d // f + 1):
        z = d - f * t
        generators = max(z, t)
        fixed_choices = involutions(z) if J == 2 else 2 ** (z * z)
        bits = f * t * t + (u - d) * generators + u - d + z
        candidates.append(fixed_choices << bits)
    return prime_part(gl(d), q) * max(candidates, default=0)


def count(m, q):
    a = m - q.bit_length()
    normal = sum(
        rank_bound(a, d) * (prime_part(q - 1, 2) ** d + prime_part(gl(d), q))
        for d in range(1, a + 1)
    )
    result = normal
    j = 1
    while 2**j <= prime_part(q - 1, 2):
        u = a - j
        result += sum(
            rank_bound(u, d) * kernel_weight(q, 2**j, u, d) for d in range(1, u + 1)
        )
        j += 1
    return result


def main():
    primes = (5, 7, 11, 13, 17, 19, 23, 29, 31)
    gaps = {}
    for m in range(19, 33):
        for q in primes:
            gaps[m, q] = floor_log(higman(m)) - 1 - count(m, q).bit_length()
    for q in primes:
        print(q, min((value, m) for (m, p), value in gaps.items() if p == q))
    assert min((value, m, q) for (m, q), value in gaps.items()) == (20, 32, 7)


if __name__ == "__main__":
    main()
