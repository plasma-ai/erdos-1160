"""Integer screens for a single order of solvable mixed groups."""

from pathlib import Path
from functools import cache
from math import factorial, isqrt, prod
from itertools import product

ASSETS = (
    Path(__file__).resolve().parent / "assets"
)
U = {
    n: (q + 3) // 4
    for n, q, *rest in (
        map(int, l.split())
        for l in (ASSETS / "unweighted_finite_kernels.tsv").read_text().splitlines()
    )
}


def ceildiv(x, y):
    return -(-x // y)


def lg(x):
    return (x - 1).bit_length()


def J(m):
    return (2 * m**3 - 12 * m**2 + 6 * m) // 27 - 2


def total(a):
    return min(U.get(a, 10**10), ceildiv(a**3, 8) + lg(a + 1))


R = {}


def rank(a, d):
    return (
        min(total(a), ceildiv(a * d * (a - d), 2), R.get((a, d), 10**18))
        if 0 < d < a
        else 0
    )


def load_rank(source="ceilings"):
    if source == "original":
        for row in (
            (ASSETS / "ordinary_defined_ranks_19_63.tsv").read_text().splitlines()
        ):
            n, d, k, *_ = map(int, row.split())
            R[n, d] = ceildiv(k, 4)
        for row in (
            (ASSETS / "equivariant_tower_rank_dp_20_98.tsv").read_text().splitlines()
        ):
            n, d, k = map(int, row.split())
            R[n, d] = min(R.get((n, d), 10**18), ceildiv(k, 4))
    else:
        seen = set()
        for row in (
            Path(__file__).with_name("mixed_rank_ceilings.tsv").read_text().splitlines()
        ):
            n, d, k, *_ = map(int, row.split())
            seen.add((n, d))
            R[n, d] = ceildiv(k, 4)
        assert seen == {(n, d) for n in range(19, 99) for d in range(1, n + 1)}
    for line in (
        Path(__file__).with_name("mixed_rank_bounds.tsv").read_text().splitlines()
    ):
        n, d, e = map(int, line.split())
        R[n, d] = min(R.get((n, d), 10**18), e)


def v(p, x):
    e = 0
    while x % p == 0:
        e += 1
        x //= p
    return e


def factors(h):
    out = []
    for p in range(3, h + 1, 2):
        if p * p > h:
            break
        if h % p == 0:
            e = v(p, h)
            out.append((p, e))
            h //= p**e
    if h > 1:
        out.append((h, 1))
    return out


def dv(factors):
    ans = [1]
    for p, e in factors:
        ans = [a * p**i for a in ans for i in range(e + 1)]
    return ans


@cache
def oddweight(p):
    f = 1
    while pow(2, f, p) != 1:
        f += 1
    return ceildiv((p**64).bit_length() * ((p - 1) * v(p, 2**f - 1) + 1), f * (p - 1))


@cache
def data(h):
    factors_ = factors(h)
    flags = all(e == 1 for p, e in factors_)
    rankcap = sum(e + v(2, factorial(e if p % 4 == 1 else e // 2)) for p, e in factors_)
    # Exact upper exponent for the 2-part of Aut(F) with F odd nilpotent of order dividing h.
    jcap = sum(v(2, p**i - 1) for p, e in factors_ for i in range(1, e + 1))
    all_div = dv(factors_)
    # All fixed h groups have a Sylow tower whenever successive divisibility forces it.
    pending = list(factors_)
    while pending:
        for p, e in pending:
            if all(
                z == 1 or z % p != 1 for z in dv([(q, k) for q, k in pending if q != p])
            ):
                pending.remove((p, e))
                break
        else:
            break
    hall = sum(e * oddweight(p) for p, e in factors_) if flags or not pending else None
    options = []
    for j in range(jcap + 1):
        if flags:
            # Squarefree F is cyclic, F and Q/F have coprime orders.
            count = 0
            rr = 0
            for f in all_div:
                if f == 1:
                    continue
                orders = [p - 1 for p, e in factors_ if f % p == 0]
                aut = prod(orders)
                if aut % ((2**j) * (h // f)):
                    continue
                r = min(j, len(orders))
                choices = 2 ** (v(2, aut) * r)
                for p, e in factors_:
                    if (h // f) % p == 0:
                        choices *= p ** v(p, aut)
                count += choices
                rr = max(rr, r)
            if not count:
                continue
            if len(factors_) == 1:
                count = 1
            options.append((j, rr, lg(count)))
        else:
            rr = min(j, rankcap)
            weighted = [(j, 64)] + [(e, (p**64).bit_length()) for p, e in factors_]
            # Fixed-order solvable potential with the actual prime exponents.
            q8 = sum((e**3 + 4 * e**2 + 28 * e) * k for e, k in weighted) + 8 * sum(
                e * f * k
                for i, (e, _) in enumerate(weighted)
                for f, k in weighted[i + 1 :]
            )
            q = ceildiv(q8, 8 * 64) + sum(lg(max(1, e)) for e, k in weighted)
            fc = fitting_census(h, j)
            if fc is None:
                continue
            nq, nr = fc
            options.append((j, min(rr, nr), min(q, nq)))
    return tuple(options), hall


@cache
def fitting_census(h, j):
    # Fix nilpotent F, then the subgroup Q/F in Out(F), then its extension.
    specs = factors(h)
    counted = []
    ranks = []
    for fs in product(*(range(e + 1) for p, e in specs)):
        if not any(fs):
            continue
        for ds in product(*(range(1, f + 1) if f else (0,) for f in fs)):
            aut = 1
            fitting = 0
            coho = 0
            ambient_rank = 0
            divis = 1
            for (p, e), f, d in zip(specs, fs, ds):
                if d:
                    g = prod(p**d - p**i for i in range(d))
                    aut *= g * p ** (d * (f - d))
                    fitting += ceildiv(f * d * (f - d) * (p**64).bit_length(), 128)
                    ambient_rank += d + v(2, factorial(d if p % 4 == 1 else d // 2))
                coho += ceildiv(f * (e - f) * (e - f + 1) * (p**64).bit_length(), 128)
                divis *= p ** (e - f)
            if aut % ((2**j) * divis):
                continue
            r = min(j, ambient_rank, j - (j > sum(ds)))
            ranks.append(r)
            k = v(2, aut)
            generators = sum(e - f for (p, e), f in zip(specs, fs))
            over = (0 if j == k else k * r) + lg(aut) * generators
            counted.append(fitting + coho + over)
    return (max(counted) + lg(len(counted)), max(ranks)) if counted else None


def basic(a, b):
    # rho=84/53, a common denominator clears both quadratic and cubic terms.
    den = 8 * 84**2
    full = ceildiv(
        (a**3 + 4 * a * a + 8 * a * b + 36 * (a + b)) * 84**2
        + b**3 * 53**2
        + 4 * b * b * 53 * 84,
        den,
    )
    marked = total(a) + a * a + a * b + ceildiv(3 * b**3, 5) + 4 * b * b + 14 * b
    return min(full, marked)


def actual_potential(a, h):
    terms = [(a, 64)] + [(e, (p**64).bit_length()) for p, e in factors(h)]
    q = sum((e**3 + 4 * e**2 + 28 * e) * k for e, k in terms) + 8 * sum(
        e * f * k for i, (e, _) in enumerate(terms) for f, k in terms[i + 1 :]
    )
    return ceildiv(q, 8 * 64) + sum(lg(max(1, e)) for e, k in terms)


def unipotent(d, k):
    if d <= 1:
        return 0
    cap = min(d, k)
    typ = min(d, (cap - 1) * lg(d + 1))
    return min(
        d * (d - 1), typ + 2 * min(cap, d, isqrt(2 * d)) + d * d - ceildiv(d * d, cap)
    )


def kernel_groups(a, h, j, r, n, hall, goal, cost):
    # Every generator of a rank-i 2-group of order 2^j has order at most 2^(j-i+1).
    # For these odd parts H is normal in Q by the Fitting census.
    normal_hall = h in (5, 7, 9, 11, 13, 15, 21, 25, 45, 63) or (
        h == 27 and (r >= 3 or j >= 5)
    )
    degree = 4 if h in (5, 25) else 3 if h == 7 else 2
    least = 6 if h == 7 and j > 0 else degree
    relators0 = r * (2 * j + 1 - r) // 2
    if h in (9, 15):
        relators0 = min(relators0, 3)
    if h in (45, 63):
        relators0 = min(relators0, 6)
    # For normal H with trivial action there is a normal odd Hall subgroup of G.
    # The automorphism 2-part of H is bounded by the same Fitting valuation:
    # a Sylow 2 in Aut(H) simultaneously stabilizes an odd Sylow at every prime.
    qc = data(h)[0]
    if normal_hall:
        htypes = next(q for j0, r0, q in qc if j0 == 0)
        exp = sum(v(2, p**i - 1) for p, e in factors(h) for i in range(1, e + 1))
        if (
            max(rank(a, x) + exp * x for x in range(1, a + 1)) + lg(a) + htypes
            > goal - 1
        ):
            normal_hall = False
    k = 2 ** (j - r + 1)
    rel = min(relators0, r * (2 * j + 1 - r) // 2)
    if r == 1:
        rel = 1
    for d in range(n + 1):
        hall_cost = (
            min((n + lg(h)) * d, ceildiv(hall * d, 64))
            if hall is not None
            else (n + lg(h)) * d
        )
        U = r * unipotent(d, k)
        if j == 2 and r == 2:
            U = min(U, klein(d))
        weight = U + r * d * (n - d) + n * rel
        if normal_hall:
            if d < least:
                continue
            poss = []
            for t in range(least, d + 1):
                f = d - t
                U = r * unipotent(f, k)
                if j == 2 and r == 2:
                    U = min(U, klein(f))
                poss.append(
                    U
                    + r * (t * t // degree + (f + t // degree) * (n - d))
                    + rel * (n - t)
                )
            weight = min(weight, max(poss))
        # The r labels describe disjoint quotient types, so the cost
        # already counts them. The normal branch may require another bit.
        if rank(n, d) + hall_cost + weight + lg(n + 1) + cost + int(normal_hall) > goal:
            return False
    return True


def klein(d):
    # Two commuting involutions: the regular module of F2[V4] splits off.
    # Use Gaussian binomial prefactor <4 twice, sum the image/kernel flags
    # and regular multiplicities, and bound inverse GL sizes by 4 twice.
    return ceildiv(3 * d * d, 4) + 8 + 3 * lg(d + 1)


def per_order(a, h, debug=False):
    b = lg(h)
    m = max(33, a + b)
    goal = J(m) - 2
    if actual_potential(a, h) <= goal:
        return True
    options, hall = data(h)
    for j, cap, q in options:
        if j > a:
            continue
        for r in range(1, cap + 1) if j else (0,):
            cost = (
                lg(len(options))
                + int(h == 27 and j == 4)
                + (min(q, 3) if h == 27 and j == 4 and r >= 3 else q)
            )
            n = a - j
            relators = r * (2 * j + 1 - r) // 2
            if h in (9, 15):
                relators = min(relators, 3)
            if h in (45, 63):
                relators = min(relators, 6)
            # Marks on S and linear Q-modules relative to the restriction to T.
            # Count both absolute and relative source ranks. Distinct relative ranks
            # give disjoint target ranks, but differently charged cells may coexist.
            marked = True
            typebits = (3 * (h + 1)).bit_length()
            for x in range(0 if a == 0 else 1, a + 1):
                w = a - x
                D = x * (x + 1) // 2
                if x < r:
                    continue
                u = min(n, x - r + relators)
                nd = min(n, max(0, n + u + ceildiv(typebits, 2)) // 2)
                possible = {max(0, min(n, nd + i)) for i in (-1, 0, 1, 2)}
                mark = j * x + max(
                    d * (n + u - d) + ceildiv(typebits * d, 2) for d in possible
                )
                if j == 0 and hall is not None:
                    norm = ceildiv(hall * x, 64)
                    mark = min(mark, norm)
                if rank(a, x) + mark + cost + lg(a + 1) <= goal:
                    continue
                relmark = mark + (x - r) * r
                if j == 0:
                    relmark = min(
                        x * x + ceildiv(hall * x, 64) if hall is not None else 10**15,
                        x * x + ceildiv(typebits * x, 2),
                    )
                if D >= 2 * w + b and b * (D - 2 * w - b) >= relmark + cost + 2:
                    continue
                marked = False
                break
            if marked:
                continue

            # Select the Hall action up to conjugacy on P, then lift T generators
            # and prescribe relators. This handles cases where the Sylow mark fails.
            def kernel(d):
                hall_cost = (
                    min((n + b) * d, ceildiv(hall * d, 64))
                    if hall is not None
                    else (n + b) * d
                )
                return rank(n, d) + hall_cost + r * n * d + n * relators

            if (
                max((kernel(d) for d in range(n + 1)), default=0) + lg(n + 1) + cost
                <= goal
            ):
                continue
            if j >= 1 and kernel_groups(a, h, j, r, n, hall, goal, cost):
                continue
            if r == 1 and hall is not None:
                width = 2**j
                all_good = True
                for d in range(n + 1):
                    # Every outer action of T on P lifts to a prescribed actual
                    # automorphism up to its action on the Frattini quotient.
                    cap = min(width, d)
                    if cap == 0:
                        jordan = 0
                        parts = 0
                    else:
                        parts = min(d, (cap - 1) * lg(d + 1))
                        jordan = min(
                            d * d,
                            parts + 2 * (cap - 1) + ceildiv((width - 1) * d * d, width),
                        )
                    kernel_absolute = (
                        rank(n, d) + ceildiv(hall * d, 64) + jordan + d * (n - d) + n
                    )
                    if kernel_absolute + lg(n + 1) + cost <= goal:
                        continue
                    type_cost = parts + ceildiv(typebits * d, 2)
                    kernel_relative = d * d + type_cost + d * (n - d) + n
                    shift = b + j
                    D = d * (d + 1) // 2
                    if (
                        D >= 2 * (n - d) + shift
                        and shift * (D - 2 * (n - d) - shift)
                        >= kernel_relative + cost + 2
                    ):
                        continue
                    all_good = False
                    break
                if all_good:
                    continue
            if debug:
                print("failed j,r,q,n,first x", j, r, q, n, x)
            return False
    return True


def main():
    from collections import defaultdict

    bad = defaultdict(list)
    total_pairs = 0
    for b in range(3, 330):
        for a in range(1, 331 - b):
            if basic(a, b) <= J(max(33, a + b)) - 2:
                continue
            for h in range(2 ** (b - 1) + 1, 2**b, 2):
                total_pairs += 1
                if not per_order(a, h):
                    bad[h].append(a)
    print("failed initial shell screen (a,h)", total_pairs, flush=True)
    for h, vals in bad.items():
        print(h, len(vals), min(vals), max(vals), flush=True)
    if bad:
        raise SystemExit("Uncovered individual orders")
    print("Verified every remaining individual order", flush=True)


if __name__ == "__main__":
    import sys

    load_rank("original" if "--original" in sys.argv else "ceilings")
    main()
