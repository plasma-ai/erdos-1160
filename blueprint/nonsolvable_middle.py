"""Bound the nonsolvable contribution at each order in the finite interval."""

from fractions import Fraction
from functools import cache
from math import ceil, factorial
from pathlib import Path
import sys


ASSETS = Path(__file__).resolve().parent / "assets"
sys.path.insert(0, str(ASSETS))
from nonsolvable_small_odd_shells import core_free_quotients
from mixed_finite import relators
from nonsolvable_cofactor_twenty_one_small import higman_floor, involution_weight, sylow_order


def ceil_log(value):
    return (value - 1).bit_length()


def log_upper(value):
    return Fraction(ceil_log(value**64), 64)


def log_sum(exponents):
    return max(exponents) + ceil_log(len(exponents))


def lower(m):
    return (2*m**3 - 12*m**2 + 6*m - 54)//27


def rows(name):
    for line in (ASSETS / name).read_text().splitlines():
        yield tuple(map(int, line.split()))


TOTAL = {a: (q+3)//4 for a, q, *_ in rows("unweighted_finite_kernels.tsv")}
RANK = {(a, d): (q+3)//4 for a, d, q, *_ in rows("ordinary_defined_ranks_19_63.tsv")}


@cache
def central_rank(a, d):
    if a == d or d == 1:
        return 0
    if a == d+1:
        return d + ceil_log(d//2+1)
    return central_rank(a-1,d) + relators(a-1,d)


for a in range(1, 27):
    for d in range(1, a+1):
        e = central_rank(a, d)
        RANK[a, d] = min(RANK.get((a, d), e), e)


@cache
def total(a):
    return min(TOTAL.get(a, a**3+1), (a**3+7)//8 + ceil_log(a+1))


@cache
def rank(a, d):
    if d in (1, a):
        return 0
    return min(total(a), (a*d*(a-d)+1)//2, RANK.get((a, d), a**3+1))


def quotient_band(s):
    fmax = 10*s//59
    best = Fraction(0)
    for t in range(1, fmax+1):
        log_factorial = log_upper(factorial(t))
        ell = min(s, max(Fraction(59*t,10), (s-log_factorial)/2))
        best = max(best, (s-ell)*(ell+log_factorial))
    # At most 2^e possible orders and two simple groups per order.
    # The size-list contribution and type lists together cost at most 2s+1 bits.
    correction = Fraction((s-1)**2,3) + Fraction(15*(s-1),4) + Fraction(1,2)
    return 1 << max(0, ceil(2*s+1+best-correction))


bands = [0]*6
running = 0
for s in range(6, 331):
    running += quotient_band(s)
    bands.append(ceil_log(running))


RHO = Fraction(84, 53)
GAMMA = Fraction(9, 4)


@cache
def odd_cost(b):
    cubic = max((b-GAMMA)**3/RHO**2 + GAMMA, RHO+(b-RHO)**3/GAMMA**2)
    return cubic/8 + b*b/(4*RHO) + Fraction(b,3)


def absolute(j, b, cap):
    # The last two terms can be held constant when taking a convex maximum in j.
    x = j+b
    value = Fraction(j**3,8) + Fraction(j*j,4) + odd_cost(b)
    value += Fraction(x*x,3) + Fraction(7*x,2) + ceil_log(cap) + bands[cap+b]
    return ceil(value)


def large_shell(a, b):
    direct = absolute(a, b, a)
    limit = min(a, (16*b-15)//10)
    costs = []
    for j in (2, limit):
        n = a-j
        # Since 3(2^b+1) <= 2^(b+2) in these shells.
        costs.append(absolute(j, b, limit) + j*a + n*n + (n*(b+2)+1)//2)
    return min(direct, total(a) + max(costs) + ceil_log(limit-1))


def sylow_cost(a, d, h, j):
    n = a-j
    c = ceil_log(3*(h+1))
    full = n*n + (n*c+1)//2
    twice = 2*(n+d+j*(j-1)//2) + c
    return j*d + min(full, (twice**2+15)//16)


def fixed_kernel(a, d, h, j):
    n = a-j
    involution = d*(n-d)+(d*d+1)//2+ceil_log(d+1)+2
    if h in (15, 21):
        # One odd generator and one involution. Every Sylow 2-subgroup is
        # a Klein four or dihedral group, each with a three-relator presentation.
        return 3*n+(3*d+1)//2+involution
    if h in (75, 105):
        return (1 if j == 2 else 2)*n*d+3*d+j*(j+1)//2*n
    # At the minimum 2-exponent there is only one involution and the odd generators.
    other = 0 if j == (2 if h == 45 else 3) else n*d
    return involution+other+3*d+j*(j+1)//2*n


def small_odd(a, h, quotients):
    q = [(j, ceil_log(count)) for j, count in quotients.items() if j <= a]
    if not q:
        return None
    if h in (15, 21):
        q = [(j, 0) for j, _ in q]
    rank_blind = log_sum([count + total(a) + sylow_cost(a, a, h, j) for j, count in q])
    target = lower(max(28, a+h.bit_length()))
    if target-rank_blind >= 64:
        return rank_blind

    if h in (15, 21, 45, 63, 75, 105):
        core = []
        for j, count in q:
            n = a-j
            exps = [rank(n,d) + fixed_kernel(a, d, h, j) for d in range(1,n+1)]
            core.append(count+(log_sum(exps) if exps else 0))
        marked = log_sum(core)
        if target-marked >= 64:
            return marked
        rank_blind = min(rank_blind, marked)

    ranked = [count + log_sum([rank(a,d) + sylow_cost(a,d,h,j) for d in range(1,a+1)])
              for j,count in q]
    return min(rank_blind, log_sum(ranked))


def early_odd_parts():
    quotients = {15: ((6,5,1), (7,5,3)), 21: ((8,7,2), (9,3,3))}
    for h, cases in quotients.items():
        margins = {}
        for a in range(2,29-h.bit_length()):
            m = max(19, a+h.bit_length())
            count = 0
            for b,p,c in cases:
                n = a+h.bit_length()-b
                if n < 0:
                    continue
                if n == 0:
                    count += 1
                    continue
                for d in range(1,n+1):
                    cap = min(central_rank(n,d), n*d*(n-d)//2)
                    shift = cap + d*(n-d) + c*n - d
                    count += sylow_order(d,p)*involution_weight(d) << shift
            if count:
                gap = higman_floor(m)-ceil_log(count)
                margins[m] = min(margins.get(m,gap),gap)
        if set(margins) != set(range(19, 29)) or min(margins.values()) < (21 if h == 15 else 165):
            raise ArithmeticError("The early fixed-kernel comparison failed.")
        if h == 15:
            assert min(margins[m] for m in range(19, 28)) >= 39
        print("Early odd part", h, "m=19..28", list(margins.values()),flush=True)


def main():
    early_odd_parts()
    worst = {}
    def save(label, a, b, upper):
        m = max(28, a+b)
        record = (lower(m)-upper, m, a, b)
        if label not in worst or record < worst[label]:
            worst[label] = record

    eligible = 0
    for h in range(15,1024,2):
        q = core_free_quotients(h)
        if not q:
            continue
        eligible += 1
        b = h.bit_length()
        for a in range(2,331-b):
            upper = small_odd(a,h,q)
            if upper is not None:
                save(h if h in (15,21,45,63,75,105) else "other small odd parts",a,b,upper)
    assert eligible == 59
    for b in range(11,329):
        for a in range(2,331-b):
            save("large odd parts", a,b,large_shell(a,b))
    for label, values in worst.items():
        print(label, values, flush=True)
    if min(row[0] for row in worst.values()) < 19:
        raise ArithmeticError("A nonsolvable pointwise bound exceeds its budget.")


if __name__ == "__main__":
    main()
