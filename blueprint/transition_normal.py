"""Check the normal Sylow contribution at the four transition exponents."""

from functools import cache
from itertools import combinations
from math import comb, prod
from pathlib import Path
import sys

from transition_orbits import gaussian, gl, orbits, partitions

assets = (
    Path(__file__).resolve().parent / "assets"
)
sys.path.insert(0, str(assets))
from cohomology_12288 import order_three_actions
from tensor_kernel_bounds import tensor_extension_exponent


@cache
def types(n, d=0):
    return tuple(p for p in partitions(n) if not d or len(p) == d)


@cache
def automorphisms(b):
    size = 1 << sum(min(i, j) for i in b for j in b)
    for i in set(b):
        m = b.count(i)
        size = (size >> (m * m)) * gl(m)
    return size


@cache
def profiles(a, k):
    if k == 0:
        return ((1, 0),)
    return tuple(
        (c, v)
        for c in range(2, k + 2)
        for v in range(1, min(k - c + 2, comb(len(a), 2)) + 1)
        if c != 2 or k <= v * a[-2]
    )


@cache
def cohom(a, k, c, v):
    return tensor_extension_exponent(sum(a) + k, len(a), k, c, v)


@cache
def seed(a, b):
    d, v = len(a), len(b)
    n = sum(min(x, z) for x in a for z in b)
    n += sum(min(x, y, z) for x, y in combinations(a, 2) for z in b)
    upper = (1 << n) // automorphisms(b)
    if b[-1] == 1:
        upper = min(upper, orbits(d, sum(x > 1 for x in a), 0, v))
    return upper


@cache
def ordinary(a, k, c, v):
    if c == 1:
        return 1
    if c == 2:
        return sum(seed(a, b) for b in types(k, v) if b[-1] <= a[-2])
    result = 0
    for w in range(1, k - v + 1):
        if (c - 1, v) not in profiles(a, k - w):
            continue
        prev = ordinary(a, k - w, c - 1, v)
        E = cohom(a, k - w, c - 1, v)
        for b in types(w):
            if b[-1] > a[-2]:
                continue
            count = gaussian(E, w) if b[-1] == 1 else (1 << (w * E)) // automorphisms(b)
            result += prev * count
    return result


@cache
def parabolic(d, j):
    aut = gl(d) // gaussian(d, j)
    mul = 3 + (j // 2 + 1) * ((d - j) // 2 + 1) if 0 < j < d else d // 2 + 3
    return aut * mul


@cache
def stabilizer(j, r):
    sp = (1 << (r * r)) * prod((1 << (2 * i)) - 1 for i in range(1, r + 1))
    return (gl(j - 2 * r) * sp) << (2 * r * (j - 2 * r))


@cache
def cost(d, v, p):
    # Bound |image Aut(P)| times its number of normal Sylow actions.
    weight = (1 << d) + order_three_actions(d)
    candidates = []
    for r in range(1, d // 2 + 1):
        for j in range(2 * r, min(d, 2 * r * v) + 1):
            if v > comb(j, 2):
                continue
            if r == 1 and v >= 2 and j != v + 1 and not (j == 3 and v <= 3):
                continue
            stabilizes = stabilizer(j, r) * gl(d) // (gaussian(d, j) * gl(j))
            candidates.append(
                min(
                    parabolic(d, j),
                    parabolic(d, p),
                    stabilizes * ((1 << v) - 1) * weight,
                )
            )
    return max(candidates, default=parabolic(d, p))


@cache
def charged(a, k, c, v):
    d = len(a)
    w = sum(a) - d + k
    p = sum(x > 1 for x in a)
    u = min(w, p + v)
    D = comb(d + 1, 2)
    A = cost(d, v, p)
    z = next(
        (
            z
            for z in range(1, w - c + 3)
            if 4 * A * gaussian(z + 2, 2) > gaussian(D - u, 2)
        ),
        None,
    )
    if z is None:
        return 0
    bare = ordinary(a, k, c, v)
    z = max(0, z - p)
    if not z:
        return bare
    if z > k:
        return 0
    quotient_sum = sum(
        ordinary(a, k - z, c0, v0) * gaussian(cohom(a, k - z, c0, v0), z)
        for c0, v0 in profiles(a, k - z)
        if c - 1 <= c0 <= c and v0 <= v <= v0 + z
    )
    return min(bare, quotient_sum)


def main():
    low, high = map(int, sys.argv[1:3]) if len(sys.argv) > 2 else (27, 30)
    ds = (
        range(1, high + 1)
        if len(sys.argv) < 5
        else range(int(sys.argv[3]), int(sys.argv[4]) + 1)
    )
    for n in range(low, high + 1):
        counts = []
        for d in ds:
            if d > n:
                continue
            total = len(types(n, d))
            if d >= 2:
                for k in range(1, n - d + 1):
                    for a in types(n - k, d):
                        total += sum(charged(a, k, c, v) for c, v in profiles(a, k))
            weight = (1 << d) + order_three_actions(d)
            elementary = 1 << (n * d * (n - d) // 2)
            counts.append(weight * min(total, elementary))
            print(n, d, counts[-1].bit_length(), flush=True)
        value = sum(counts)
        assert value < 1 << (1425, 1586, 1780, 1976)[n - 27]
        bits = (1442, 1611, 1792, 1982)[n - 27]
        print("total", n, value.bit_length(), bits, flush=True)
        assert 4 * value < 1 << bits


if __name__ == "__main__":
    main()
