"""Bound 2-group counts from the layer and breadth sums of Li and Qiao v3."""

import argparse
from fractions import Fraction
from functools import cache
from math import comb, prod
from pathlib import Path


@cache
def gaussian(n, k):
    """Number of k-dimensional subspaces of an n-dimensional binary space."""
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    return prod((1 << (n - i)) - 1 for i in range(k)) // prod((1 << (k - i)) - 1 for i in range(k))


@cache
def general_linear(z):
    return prod((1 << z) - (1 << j) for j in range(z))


@cache
def isotropic_spaces(d, h, j):
    """Count h-spaces isotropic for one alternating form of rank 2j."""
    radical = d - 2 * j
    result = 0
    for t in range(max(0, h - radical), min(j, h) + 1):
        isotropic = prod((1 << (2 * j - i)) - (1 << i) for i in range(t))
        isotropic //= general_linear(t)
        result += (gaussian(radical, h - t) * isotropic) << (t * (radical - h + t))
    return result


@cache
def form_count(d, j):
    symplectic = (1 << (j * j)) * prod((1 << (2 * i)) - 1 for i in range(1, j + 1))
    return gaussian(d, 2 * j) * (general_linear(2 * j) // symplectic)


@cache
def map_count(d, s, r):
    """Bound normalized maps using the incidence of low-rank forms and isotropic spaces."""
    ambient = comb(d, 2)
    bound = 1 << (r * (ambient - r))
    h = s - 1
    grassmannian = gaussian(d, h)
    maximum_rank = d // 2
    incidences = [isotropic_spaces(d, h, j) for j in range(1, maximum_rank + 1)]
    low_forms = 0
    for j in range(1, maximum_rank):
        low_forms += form_count(d, j)
        high_coverage = max(incidences[j:])
        needed = grassmannian - ((1 << r) - 1) * high_coverage
        if needed <= 0:
            continue
        improvement = max(incidences[:j]) - high_coverage
        if improvement <= 0:
            return 0
        required = (needed + improvement - 1) // improvement
        if required > min(low_forms, (1 << r) - 1):
            return 0
        tuples = 1
        witnesses = 1
        for k in range(1, r + 1):
            available = required + 1 - (1 << (k - 1))
            if available <= 0:
                break
            tuples *= low_forms - k + 1
            witnesses *= available
            completions = gaussian(ambient - k, r - k)
            bound = min(bound, tuples * completions // witnesses)
    return bound


@cache
def flags(s, r):
    """Choose the defining pairs in each nonempty block of the Sims flag."""
    if s == 1:
        return int(r == 0)
    return sum(comb(s - 1, k) * flags(s - 1, r - k)
               for k in range(1, min(s - 1, r - s + 2) + 1))


@cache
def power_weights(size, rank, exponent):
    if rank == 0:
        return int(size == 0)
    if size < rank or size > exponent * rank:
        return 0
    if exponent >= size - rank + 1:
        return gaussian(size - 1, rank - 1)
    return sum(power_weights(size - a, rank - 1, exponent) << ((rank - 1) * (a - 1))
               for a in range(1, min(exponent, size - rank + 1) + 1))


def coarse_tail(d, s, r, v, t):
    """Uniform upper bound for data, powers and commutators after layer two."""
    if not t:
        return 1
    u = v + t
    slope = s * u - comb(d - s, 2)
    remote = (u * u - v * v - 3 * t - 2 * v + 2) // 2
    low = (t + s - 1) // s
    crossing = 1 + remote // (s * u)
    choices = (low, t, min(t, max(low, crossing)), min(t, max(low, crossing + 1)))
    cost = max(s * min(remote, s * u * (b - 1)) + slope * b for b in choices)
    data = (s * max(r, t)) ** t
    shift = 3 * t - 2 + comb(t, 2) + cost
    # The caller multiplies this by first-layer factors, so round upward here.
    return (data << shift) if shift >= 0 else (data + (1 << -shift) - 1) >> -shift


@cache
def array_ratio(d, s, r, delta):
    """Upper factor after counting admissible kernels and normalizing bases."""
    outside = d - s
    ratio = Fraction(0)
    for z in range(max(0, outside - delta), outside + 1):
        for k in range(outside + 1):
            # The k-space is disjoint from the fixed s-dimensional core.
            subspaces = gaussian(outside, k) << (s * k)
            ratio += Fraction(subspaces << (z * k),
                              general_linear(z) << (s * k * r))
    return min(Fraction(1), ratio)


def adapted_basis_bound(raw, maps, d, s, r, delta):
    # Vary a fixed number of elementary outside generators. Put the core
    # centralizer intersection in the last q positions in every ordered basis.
    z = max(0, d - s - delta)
    return sum(min(raw >> (s * r * q), maps) // general_linear(z - q)
               for q in range(z + 1))


def higher_layer_sum(d, s):
    """Sum array weights above a layer, scaled by 2^(outside_pairs * rest)."""
    outside_pairs = comb(d - s, 2)

    @cache
    def breadth_weight(size, rank, next_size, next_rank, use_map):
        raw = 1 << (rank * (comb(d, 2) - rank)) if use_map else 1
        maps = map_count(d, s, rank) if use_map else 1
        cap = (s * rank - next_rank) * next_size
        total = 0
        for b in range((next_size + s - 1) // s, min(size, next_size) + 1):
            leading_cost = min(b * s * (rank + next_size - b + 1), cap)
            choices = min(raw, maps << (outside_pairs * b)) if use_map else 1
            total += choices << (leading_cost + outside_pairs * (next_size - b))
        return total

    @cache
    def transition(size, rank, next_size, exponent, first, use_map):
        pairs = s * rank
        if first:
            pairs -= sum(max(0, k - 2, rank + comb(k - 1, 2) - comb(s, 2)) for k in range(1, s + 1))
        choices = []
        for next_rank in range((next_size + exponent - 1) // exponent, min(next_size, pairs) + 1):
            generators = comb(pairs, next_rank) * power_weights(next_size, next_rank, exponent)
            weight = generators * breadth_weight(size, rank, next_size, next_rank, use_map)
            choices.append((next_rank, weight))
        return pairs, choices

    @cache
    def count(size, rank, rest, exponent, first=False, use_map=False):
        if not rest:
            return map_count(d, s, rank) if use_map else 1
        exponent = min(exponent, size - rank + 1)
        total = 0
        for next_size in range(1, min(rest, s * size) + 1):
            tail = rest - next_size
            pairs, choices = transition(size, rank, next_size, exponent, first, use_map)
            subtotal = sum(weight * count(next_size, next_rank, tail, exponent)
                           for next_rank, weight in choices)
            total += subtotal << (pairs * tail)
        return total

    return count


def layer_bound(n, comparison, *, rank_range=None):
    """Bound all abelian types and the nonabelian groups in the selected ranks."""
    if rank_range is None:
        rank_range = range(2, n)
    # At most one abelian type per composition of n.
    total = 1 << (n - 1)
    profile_budget = (1 << (comparison // 4)) // n ** 6
    rank_bounds = {1: 1, n: 1}
    for d in rank_range:
        elementary = 1 << (n * d * (n - d) // 2)
        # An elementary bound already within this share suffices.
        if elementary ** 4 * (n ** 4) <= (1 << comparison):
            total += elementary
            rank_bounds[d] = elementary
            continue
        subtotal = 0
        for s in range(2, min(d, n - d + 1) + 1):
            higher = higher_layer_sum(d, s)
            for u in range(s - 1, n - d + 1):
                delta = n - d - u
                first = gaussian(n - u - 1, d - 1)
                exponent = 1 + delta // 2
                for r in range(s - 1, min(comb(s, 2), u) + 1):
                    flag_choices = flags(s, r)
                    for v in range(r, min(u, r + comb(delta, 2)) + 1):
                        t = u - v
                        coefficients = first * power_weights(v, r, exponent) * flag_choices
                        if not coefficients:
                            continue
                        main_shift = (comb(d + 1, 2) - r) * u + r * t
                        coarse = (coefficients * coarse_tail(d, s, r, v, t)) << main_shift
                        if coarse <= profile_budget:
                            subtotal += coarse
                            continue
                        ratio = array_ratio(d, s, r, delta)
                        coarse = coarse * ratio.numerator // ratio.denominator
                        if coarse <= profile_budget:
                            subtotal += coarse
                            continue
                        arrays = coefficients * higher(v, r, t, exponent, first=True)
                        shift = main_shift - comb(d - s, 2) * t
                        numerator = (arrays * ratio.numerator) << max(0, shift)
                        denominator = ratio.denominator << max(0, -shift)
                        plain = numerator // denominator
                        map_shift = shift - r * (comb(d, 2) - r)
                        refined = coefficients * higher(v, r, t, exponent, first=True, use_map=True)
                        refined = (refined << max(0, map_shift)) >> max(0, -map_shift)
                        raw_count = (arrays << max(0, shift)) >> max(0, -shift)
                        adapted = adapted_basis_bound(raw_count, refined, d, s, r, delta)
                        subtotal += min(plain, refined, adapted)
            higher.cache_clear()
            if subtotal >= elementary:
                break
        total += min(subtotal, elementary)
        # The total already includes all abelian types. A separate rank
        # comparison also needs the abelian types on precisely d generators.
        rank_bounds[d] = min(subtotal + comb(n - 1, d - 1), elementary)
    return total, rank_bounds


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    parser.add_argument("start", type=int)
    parser.add_argument("stop", type=int)
    args = parser.parse_args()
    expected = set(range(args.start, args.stop + 1))
    seen = set()
    for line in args.table.read_text().splitlines():
        n, quarter_bits, *_ = map(int, line.split())
        if n in expected:
            if n in seen:
                raise ArithmeticError(f"Duplicate layer table row at exponent {n}.")
            seen.add(n)
            bound, _ = layer_bound(n, quarter_bits)
            used = (bound ** 4 - 1).bit_length()
            if used > quarter_bits:
                raise ArithmeticError(f"Layer bound exceeds the table at exponent {n}.")
            print(n, used, quarter_bits, quarter_bits - used, flush=True)
    if seen != expected:
        raise ArithmeticError(f"Missing layer table exponents: {sorted(expected - seen)}.")


if __name__ == "__main__":
    main()
