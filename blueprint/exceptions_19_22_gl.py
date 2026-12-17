"""Count Grassmannian orbits in the quadratic module using conjugacy classes of GL."""

from functools import cache
from math import prod, lcm
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from exceptions_19_22_rank import abelian_types
from elementary_central_burnside import primary_poly
from cohomology_12288 import gl


def multiply(a, b):
    val = 0
    while b:
        if b & 1:
            val ^= a
        a <<= 1
        b >>= 1
    return val


def remainder(f, g):
    while f.bit_length() >= g.bit_length():
        f ^= g << (f.bit_length() - g.bit_length())
    return f


@cache
def irreducibles(d):
    result = []
    for i in range(1, d + 1):
        for p in range((1 << i) + 1, 2 << i, 2):
            if all(remainder(p, g) for g in result if 2 * (g.bit_length() - 1) <= i):
                result.append(p)
    return tuple(result)


@cache
def order(f):
    k = 1
    u = remainder(2, f)
    while u != 1:
        k += 1
        u = remainder(u << 1, f)
    return k


@cache
def types(d):
    if not d:
        return ((),)
    return tuple(
        ((f, b), *rest)
        for f in irreducibles(d)
        for k in range(1, d // (f.bit_length() - 1) + 1)
        for b in abelian_types(k)
        for rest in types(d - k * (f.bit_length() - 1))
        if not rest or f < rest[0][0]
    )


def data(typ, d):
    cols = []
    centralizer = 1
    ordr = 1
    for f, b in typ:
        degree = f.bit_length() - 1
        q = 2**degree
        end = sum(min(i, j) for i in b for j in b)
        aut = q**end
        for h in set(b):
            k = b.count(h)
            aut = aut // q ** (k * k) * prod(q**k - q**i for i in range(k))
        centralizer *= aut
        ordr = lcm(ordr, order(f))
        for m in b:
            g = 1
            for j in range(m):
                g = multiply(g, f)
            name = g.bit_length() - 1
            offset = len(cols)
            cols.extend(1 << (offset + i) for i in range(1, name))
            cols.append((g ^ (1 << name)) << offset)
    cols.extend(1 << i for i in range(len(cols), d))
    return cols, centralizer, ordr


def write_counts(d, cutoff, exe, t):
    size = gl(t)
    computations = []
    weights = []
    lines = []
    for typ in types(t):
        cols, centralizer, ordr = data(typ, d)
        ps = [p for p in irreducibles(cutoff) if ordr % order(p) == 0]
        computations.append(ps)
        weights.append(size // centralizer)
        lines.append(" ".join(map(str, [d, len(ps), *cols, *ps])))
    assert sum(weights) == size
    output = run(
        [exe], input="\n".join(lines) + "\n", text=True, capture_output=True, check=True
    ).stdout.splitlines()
    totals = [0] * (cutoff + 1)
    for ps, weight, line in zip(computations, weights, output, strict=True):
        ways = [1] + [0] * cutoff
        for f, counts in zip(ps, line.split(";")[:-1], strict=True):
            if not counts:
                continue
            e = f.bit_length() - 1
            primary = primary_poly(
                tuple(map(int, counts.rstrip(",").split(","))), 2**e, cutoff // e
            )
            ways = [
                sum(ways[i - k * e] * primary[k] for k in range(i // e + 1))
                for i in range(cutoff + 1)
            ]
        for k, count in enumerate(ways):
            totals[k] += count * weight
    for k, T in enumerate(totals):
        assert T % size == 0
        print(d, k, T // size, flush=True)


if __name__ == "__main__":
    import sys

    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "blocks"
        source = Path(__file__).with_name("exceptions_19_22_blocks.cpp")
        run(["c++", "-std=c++17", "-O3", str(source), "-o", str(exe)], check=True)
        for arg in sys.argv[1:]:
            d = int(arg)
            write_counts(d, min(12, 20 - d), exe, min(d, 11))
