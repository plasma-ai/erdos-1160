"""Bound groups of order 2^n by their abelianization and last lower central layer."""

from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path
import sys


ASSETS = (
    Path(__file__).resolve().parent / "assets"
)
sys.path.insert(0, str(ASSETS))
from cofactor_three_class_two import shear_orbits
from cohomology_12288 import gl
from elementary_central_burnside import gaussian, partitions
from main_order_49152 import tighter_profiles
from tensor_kernel_bounds import tensor_extension_exponent


@cache
def abelian_types(n, rank=0):
    return tuple(a for a in partitions(n) if not rank or len(a) == rank)


@cache
def abelian_automorphisms(b):
    order = 1 << sum(min(i, j) for i in b for j in b)
    for h in set(b):
        multiplicity = b.count(h)
        order = (order >> (multiplicity**2)) * gl(multiplicity)
    return order


@cache
def orbit_table():
    path = Path(__file__).with_name("exceptions_19_22_gl.tsv")
    return {
        (d, k): value
        for d, k, value in (
            map(int, line.split()) for line in path.read_text().splitlines()
        )
    }


@cache
def layers(a, k, c, v):
    d = len(a)
    n = k + sum(a)
    total = 0
    if c == 2:
        for b in abelian_types(k, v):
            if b[-1] > a[-2]:
                continue
            powers = sum(min(i, q) for i in a for q in b)
            commutators = sum(min(i, j, q) for i, j in combinations(a, 2) for q in b)
            total += (1 << (powers + commutators)) // abelian_automorphisms(b)
        if k == v:
            ambient = min(
                orbit_table().get((d, k), shear_orbits(d, k)), shear_orbits(d, k)
            )
            f = a.count(1)
            total = min(total, ambient * (gl(d) // gl(f)))
            if f == d:
                canonical_form = (d // 2) * gaussian(comb(d, 2) - 1, k - 1, 2)
                total = min(total, canonical_form << (d * k))
        return total

    for t in range(1, k):
        if (c - 1, v) not in tighter_profiles(n - t, d, k - t):
            continue
        cohomology = tensor_extension_exponent(n - t, d, k - t, c - 1, v)
        if sum(a) - d <= 1 and c - 1 >= 3:
            D = comb(d + 1, 2)
            if v == 1:
                cohomology = min(cohomology, D + k - t)
            elif v == 2:
                cohomology = min(cohomology, D + 4 * (k - t) - 5)
        for b in abelian_types(t):
            if b[-1] > a[-2]:
                continue
            factor = (1 << (t * cohomology)) // abelian_automorphisms(b)
            if a[-2] == 1:
                factor >>= max(0, d - 1 - v)
            total += layers(a, k - t, c - 1, v) * factor
    return total


@cache
def kernels(n, d):
    if d in (1, n):
        return 1
    total = len(abelian_types(n, d))
    for k in range(1, n - d + 1):
        for a in abelian_types(n - k, d):
            for c, v in tighter_profiles(n, d, k):
                total += layers(a, k, c, v)
    return min(total, 1 << (n * d * (n - d) // 2))
