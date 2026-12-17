"""Compare the groups of order 3 * 2^(m-2) with a Higman family."""

import argparse
import sys
from fractions import Fraction
from functools import cache
from math import comb, floor, prod
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

import layer_count as layers


ASSETS = Path(__file__).resolve().parent / "assets"


def log_ceiling(value):
    return (value - 1).bit_length()


def higman_floor(m):
    d = (2 * m - 1) // 3
    w = m - d
    count = layers.gaussian(comb(d + 1, 2), w) // layers.general_linear(d)
    return count.bit_length() - 1


@cache
def three_cycles(d):
    n = d // 2
    counts = [0] * (n + 1)
    permutations = 1
    for k in range(n // 3 + 1):
        rest = n - 3 * k
        for v in range(rest + 1):
            counts[2 * k + v] += permutations * 9**k * comb(rest, v) * (1 << v)
        permutations = permutations * rest * (rest - 1) * (rest - 2) // (3 * (k + 1))
    return counts


@cache
def reflection_vectors(f, j):
    return layers.gaussian(f, j) * layers.gaussian(f-j, j) * layers.general_linear(j)


@cache
def semilinear(a):
    return prod(4**a - 4**i for i in range(a)) // layers.general_linear(a)


@cache
def action_count(n, d):
    w = n - d
    total = 0
    for a, multiplicity in enumerate(three_cycles(d)[1:], 1):
        f = d - 2*a
        fixed = sum(reflection_vectors(f, j) << ((f-j+a+1)*w + f-2*j)
                    for j in range(f // 2 + 1))
        total += multiplicity * semilinear(a) * fixed
    return total


@cache
def elementary_depth(d, s, x, rest, first):
    """Count graded, power and higher-relation choices with a common scale."""
    if not rest:
        return 1
    pairs = s*x
    if first:
        pairs -= sum(max(0, j-2, x + comb(j-1, 2) - comb(s, 2)) for j in range(1, s+1))
    outside = comb(d-s, 2)
    total = 0
    for y in range(1, min(pairs, rest)+1):
        full = layers.gaussian(pairs, y)
        low = (y+s-1)//s
        high = min(x, y)
        # Round by counting with the exact common factor 2^(outside * rest).
        choices = sum(min(full, comb(pairs, y) << (s*b*(x+y-b+1)))
                      << (outside*(y - (0 if first else b))) for b in range(low, high+1))
        choices = min(choices, full << (outside*(y - (0 if first else low))))
        next_depth = elementary_depth(d, s, y, rest-y, False)
        total += (choices*next_depth) << ((pairs-y+x)*(rest-y))
    return total


@cache
def leading_orbits(d, s, r):
    forms = comb(d, 2)
    labeled = min(layers.gaussian(forms, r), 4*layers.map_count(d, s, r))
    if d < 4:
        return labeled
    smallest = min(layers.form_count(d, j) for j in range(2, d//2+1))
    return min(labeled, 2 + labeled*((1 << r) - 1)//smallest)


@cache
def elementary_abelianization(d, s, u, r):
    outside = comb(d-s, 2)
    t = u-r
    shift = d*u + (comb(d, 2)-r-outside)*t
    return (leading_orbits(d, s, r)*elementary_depth(d, s, r, t, True)) << shift


def rank_bound(n, d, budget):
    """Apply the established layer sum separately at the required rank."""
    elementary = 1 << (n*d*(n-d)//2)
    if d == 1 or d == n or log_ceiling(elementary) <= budget:
        return elementary
    profile_budget = (1 << max(0, budget)) // n**6
    subtotal = comb(n-1, d-1)
    for s in range(2, min(d, n-d+1)+1):
        higher = layers.higher_layer_sum(d, s)
        for u in range(s-1, n-d+1):
            delta = n-d-u
            first = layers.gaussian(n-u-1, d-1)
            exponent = 1 + delta//2
            for r in range(s-1, min(comb(s, 2), u)+1):
                flag = layers.flags(s, r)
                for v in range(r, min(u, r+comb(delta, 2))+1):
                    t = u-v
                    base = first*layers.power_weights(v, r, exponent)*flag
                    if not base:
                        continue
                    shift = (comb(d+1, 2)-r)*u + r*t
                    loose = (base*layers.coarse_tail(d, s, r, v, t)) << shift
                    if loose <= profile_budget:
                        subtotal += loose
                        continue
                    if not delta:
                        loose = min(loose, elementary_abelianization(d, s, u, r))
                        if loose <= profile_budget:
                            subtotal += loose
                            continue
                    ratio = layers.array_ratio(d, s, r, delta)
                    shift -= comb(d-s, 2)*t
                    raw = base*higher(v, r, t, exponent, first=True)
                    plain = ((raw*ratio.numerator) << max(0, shift)) // (ratio.denominator << max(0, -shift))
                    raw = (raw << max(0, shift)) >> max(0, -shift)
                    maps = base*higher(v, r, t, exponent, first=True, use_map=True)
                    shift -= r*(comb(d, 2)-r)
                    maps = (maps << max(0, shift)) >> max(0, -shift)
                    adapted = layers.adapted_basis_bound(raw, maps, d, s, r, delta)
                    subtotal += min(loose, plain, maps, adapted)
        higher.cache_clear()
        if subtotal >= elementary:
            return elementary
    return subtotal


def kernel_table():
    result = {}
    for name in ("unweighted_finite_kernels.tsv", "unweighted_map_depth_finite_kernels.tsv"):
        for row in (ASSETS/name).read_text().splitlines():
            n, q, *_ = map(int, row.split())
            result[n] = min(q, result.get(n, q))
    return result


def scalar_comparison(start, stop):
    table = kernel_table()
    least = {}
    for m in range(start, stop+1):
        j = Fraction(2*m**3-12*m**2+6*m-54, 27)
        ratio_bound = Fraction(0)
        for n, case in ((m-2, "normal"), (m-3, "neither")):
            upper = max(Fraction(min(2*n*d*(n-d), table[n]), 4) +
                        (d+1 if case == "normal" else n*d-Fraction(d*d, 2)+13)
                        for d in range(1, n+1))
            gap = j-upper-(n-1).bit_length()
            ratio_bound += Fraction(2) ** -floor(gap)
            least[case] = min((gap, m), least.get(case, (gap, m)))
        assert ratio_bound < Fraction(1, 256), m
    print("Scalar minimum gaps", least, flush=True)


def finite_comparison(start, stop, supplied):
    table = kernel_table()
    for m in range(start, stop+1):
        h = higman_floor(m)
        sums = []
        needed = 0
        provisional = sum((1 << min(n*d*(n-d)//2, (table[n]+3)//4,
                                    supplied.get((n, d), table[n]))) *
                          ((1 << (d+1)) if normal else action_count(n, d))
                          for n, normal in ((m-2, True), (m-3, False))
                          for d in range(1, n+1))
        if provisional <= (1 << (h-8)):
            print(m, h-log_ceiling(provisional), needed, flush=True)
            continue
        for n, normal in ((m-2, True), (m-3, False)):
            total = 0
            for d in range(1, n+1):
                weight = (1 << (d+1)) if normal else action_count(n, d)
                if not weight:
                    continue
                cap = h - (4*n-1).bit_length() - log_ceiling(weight)
                bits = min(n*d*(n-d)//2, (table[n]+3)//4,
                           supplied.get((n, d), table[n]))
                if bits <= cap:
                    bound = 1 << bits
                else:
                    needed += 1
                    bound = min(1 << bits, rank_bound(n, d, cap))
                total += bound*weight
            sums.append(total)
        gap = h - log_ceiling(sum(sums))
        print(m, gap, needed, flush=True)
        assert gap >= 8, (m, gap)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int)
    args = parser.parse_args(sys.argv[1:] or ["33", "330"])
    supplied = {}
    if args.first <= 97:
        rows = (ASSETS/"ordinary_defined_ranks_19_63.tsv").read_text().splitlines()
        if min(args.last-2, 95) >= 64 and args.first <= 97:
            with TemporaryDirectory() as temporary:
                binary = Path(temporary)/"rank"
                run(["c++", "-std=c++17", "-O3", str(ASSETS/"ordinary_depth_defined_rank_bounds.cpp"),
                     "-o", str(binary)], check=True)
                rows += check_output([str(binary), "64", str(min(args.last-2, 95))],
                                     text=True).splitlines()
        for line in rows:
            n, d, q, *_ = map(int, line.split())
            supplied[n, d] = (q+3)//4
        finite_comparison(args.first, min(args.last, 97), supplied)
    if max(args.first, 98) <= args.last:
        scalar_comparison(max(args.first, 98), args.last)
