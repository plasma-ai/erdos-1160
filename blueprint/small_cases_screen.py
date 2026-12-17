"""Screen all pointwise orders at exponents 15 through 18."""

from functools import cache
from math import comb

from small_cases_check import (
    binary_ranks,
    normal_count,
    replace_involution_tables,
)
from horn_counts import horn_counts
from cohomology_12288 import gl, higman_lower, prime_part
from nonsolvable_262144 import RADICAL_FREE
from s3_kernel_16384 import bounds as s3_bounds
import other_32768 as fitting
import odd_cofactor_262144


def prime_cofactor(a, p):
    e = fitting.degree(p)
    v = ((p - 1) & -(p - 1)).bit_length() - 1
    answer = sum(
        count * (2 ** (v * d) + prime_part(gl(d), p))
        for d, count in binary_ranks(a).items()
    )
    for j in range(1, min(a, v) + 1):
        n = a - j
        for d, count in binary_ranks(n).items():
            if d < e:
                continue
            maximum = 0
            for t in range(e, d + 1, e):
                f = d - t
                linear = odd_cofactor_262144.unipotent_count(f, 1, 2**j)
                moving = gl(t // e, 2**e)
                choices = linear * moving * 2 ** ((f + t // e) * (n - d) + n - t)
                maximum = max(maximum, choices)
            answer += count * prime_part(gl(d), p) * maximum
    return answer


def odd_fifteen_nonsolvable(a):
    total = 0
    for b, relations in ((a - 2, 3), (a - 3, 6)):
        total += sum(
            count * prime_part(gl(d), 5) * 2 ** (b * (d + relations))
            for d, count in binary_ranks(b).items()
        )
    return total


@cache
def detailed_nine_fifteen(a):
    return odd_cofactor_262144.bounds(a)


def main():
    rows = horn_counts()
    limit = 2**18
    divisors = [[] for _ in range(limit)]
    for p in range(2, limit):
        if divisors[p]:
            continue
        for n in range(p, limit, p):
            q = n
            e = 0
            while q % p == 0:
                q //= p
                e += 1
            divisors[n].append((p, e))
    replace_involution_tables()
    bounds = [0] * limit
    nonsolvable = [0] * limit
    bounds[1] = 1
    higman = {
        m: higman_lower(d, w)
        for m, d, w in ((15, 9, 6), (16, 10, 6), (17, 11, 6), (18, 11, 7))
    }
    limits = {m: num // den for m, (num, den) in higman.items()}
    bad = {m: [] for m in higman}
    records = []
    three = {
        3 * 2**a: normal_count(a) + sum(s3_bounds(a - 1).values())
        for a in range(10, 17)
    }
    odd_cofactor_262144.kernels = lambda a, d: binary_ranks(a)[d]
    fitting.group_bound = lambda q: bounds[q]
    fitting.kernels = lambda a, d: binary_ranks(a)[d]
    for n in range(2, limit):
        a = (n & -n).bit_length() - 1
        odd = n >> a
        data = rows[n - 1][:2] if n <= len(rows) else [-1, -1]
        if n in three:
            bounds[n] = three[n]
        elif min(data) >= 0:
            bounds[n] = sum(data)
        elif len(divisors[n]) == 1:
            p, b = divisors[n][0]
            values = [
                sum(p ** (b * d * (b - d) // 2) for d in range(1, b + 1)),
                bounds[n // p] * p ** comb(b, 2),
            ]
            if p == 2 and b <= 16:
                values.append(sum(binary_ranks(b).values()))
            bounds[n] = min(values)
        if min(data) >= 0:
            nonsolvable[n] = data[0]
        elif len(divisors[n]) > 2:
            nonsolvable[n] = -1
        if not bounds[n] or nonsolvable[n] < 0:
            total = nonsol = RADICAL_FREE.get(n, 0)
            for p, b in divisors[n]:
                h = n // p**b
                for w in range(1, min(b, h) + 1):
                    q = n // p**w
                    modules = h // w
                    if w == 1:
                        modules = min(
                            modules,
                            (p - 1)
                            ** sum(e for s, e in divisors[q] if (p - 1) % s == 0),
                        )
                    extensions = modules * p ** (w * comb(b - w + 1, 2))
                    total += bounds[q] * extensions
                    nonsol += nonsolvable[q] * extensions
            bounds[n] = min(bounds[n], total) if bounds[n] else total
            if nonsolvable[n] < 0:
                nonsolvable[n] = nonsol if data[0] < 0 else min(nonsol, data[0])
        m = n.bit_length()
        if m not in limits or not n & (n - 1):
            continue
        if bounds[n] > limits[m] and a:
            if divisors[odd] == [(odd, 1)]:
                fallback = prime_cofactor(a, odd)
                kind = "prime"
            else:
                fallback = fitting.solvable_bound(n)
                kind = "odd Fitting"
            if odd == 15:
                nonsolvable[n] = min(nonsolvable[n], odd_fifteen_nonsolvable(a))
            if odd in (9, 15) and fallback + nonsolvable[n] > limits[m]:
                fallback = min(fallback, detailed_nine_fifteen(a)[n])
                kind = "character count"
            bounds[n] = min(bounds[n], fallback + nonsolvable[n])
            records.append(
                (
                    n,
                    kind,
                    (bounds[n] - 1).bit_length(),
                    (nonsolvable[n] - 1).bit_length() if nonsolvable[n] else "zero",
                )
            )
        if bounds[n] > limits[m]:
            bad[m].append((n, (bounds[n] - 1).bit_length()))
    for m, orders in bad.items():
        low = 2 ** (m - 1)
        maximum, index = max((bounds[n], n) for n in range(low + 1, 2 * low))
        num, den = higman[m]
        assert maximum * den < num and all(bounds[n] > 0 for n in range(low + 1, 2 * low))
        assert 10_000 * den * maximum <= (4795, 4510, 3009, 6850)[m - 15] * num
        print(
            "shell",
            m,
            "count",
            low - 1,
            "largest",
            index,
            "upper",
            maximum,
            "upper/H <=",
            (10_000 * den * maximum + num - 1) // num,
            "/10000",
            "failures",
            orders,
            flush=True,
        )
    print("Fallbacks", records)
    assert not any(bad.values())


if __name__ == "__main__":
    main()
