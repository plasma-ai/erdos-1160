"""Exact solvable mixed-order comparisons for odd parts 33 through 127."""

from fractions import Fraction as F
from functools import cache
from math import factorial, prod
from pathlib import Path

from middle_solvable_rank_split import BITS, higman, kernel_bounds, summed, upper_int

ROOT = Path(__file__).resolve().parent


def two_valuation(n):
    return (n & -n).bit_length()-1


def factorization(n):
    factors = []
    for p in range(3, n+1, 2):
        if p*p > n:
            break
        e = 0
        while n % p == 0:
            e += 1
            n //= p
        if e:
            factors.append((p,e))
    if n > 1:
        factors.append((n,1))
    return tuple(factors)


def divisors(n):
    return [d for d in range(1,n+1) if n % d == 0]


@cache
def odd_weight(p):
    return F((p**256).bit_length(),256)


def tower_exists(factors):
    pending = list(factors)
    while pending:
        for p,e in pending:
            complement_order = prod(q**f for q,f in pending if q != p)
            if all(count % p != 1 for count in divisors(complement_order)[1:]):
                pending.remove((p,e))
                break
        else:
            return False
    return True


@cache
def sylow_weight(p):
    f = 1
    while pow(2,f,p) != 1:
        f += 1
    value = (1 << f)-1
    valuation = 0
    while value % p == 0:
        valuation += 1
        value //= p
    return (valuation+F(1,p-1))*odd_weight(p)/f


def quotient_upper(j, factors, weights):
    exponents = [j, *(e for _,e in factors)]
    weights = [F(1), *weights]
    per_prime = sum((F(e**3,8)+F(e*e,2)+F(7*e,2))*weight
                    for e,weight in zip(exponents,weights))
    pairs = sum(e*f*weight for k,e in enumerate(exponents)
                for f,weight in zip(exponents[k+1:],weights[k+1:]))
    ranks = sum((e-1).bit_length() for e in exponents if e > 0)
    return per_prime+pairs+ranks


def squarefree_quotients(j, h, factors):
    count = 0
    for f in divisors(h)[1:]:
        aut_order = prod(p-1 for p,_ in factors if f % p == 0)
        if aut_order % ((1 << j)*(h//f)):
            continue
        sylow_two = 1 << two_valuation(aut_order)
        rank = min(j,sum(f % p == 0 for p,_ in factors))
        odd_choices = 1
        for p,_ in factors:
            if (h//f) % p:
                continue
            while aut_order % p == 0:
                aut_order //= p
                odd_choices *= p
        count += (sylow_two**rank)*odd_choices
    return count


def odd_part_data(h):
    factors = factorization(h)
    weights = [odd_weight(p) for p,_ in factors]
    b = h.bit_length()
    odd_mass = sum(w*e for w,(_,e) in zip(weights,factors))
    limit = sum(two_valuation(p**i-1) for p,e in factors for i in range(1,e+1))
    sum_ranks = sum(e for _,e in factors)
    rank_cap = sum(e+two_valuation(factorial(e if p % 4 == 1 else e//2))
                   for p,e in factors)
    hall_coeff = sum(e*sylow_weight(p) for p,e in factors) if tower_exists(factors) else None
    prime = len(factors)==1 and factors[0][1]==1
    squarefree = all(e==1 for _,e in factors)
    types = []
    for j in range(limit+1):
        rank = min(j,rank_cap,j-(j>sum_ranks))
        qbound = upper_int(BITS*quotient_upper(j,factors,weights))
        if squarefree:
            census = squarefree_quotients(j,h,factors)
            if census == 0:
                continue
            qbound = min(qbound,BITS*(census-1).bit_length())
        if prime:
            qbound = 0
        types.append((j,rank,qbound))
    return b, odd_mass, hall_coeff, prime, types


def tables(maximum):
    bounds=kernel_bounds()
    refined = {}
    for line in (ROOT/'unweighted_map_depth_finite_kernels.tsv').read_text().splitlines():
        n,e,*rest=map(int,line.split())
        refined[n] = F(e,4)
    assert set(refined) == set(range(19,141))
    for n,e in refined.items():
        bounds[n]=min(bounds[n],e)
    pure=[]
    for n in range(maximum+1):
        elementary=F(n**3,8)+n.bit_length()
        pure.append(upper_int(BITS*min(bounds.get(n,elementary),elementary)))
    byrank={}
    for row in (ROOT/'equivariant_tower_rank_dp_20_98.tsv').read_text().splitlines():
        n,d,e=map(int,row.split())
        byrank[n,d] = BITS*e//4
    assert set(byrank) == {(n,d) for n in range(20,99) for d in range(1,n+1)}
    byrank={(n,d): min(pure[n], BITS*n*d*(n-d)//2,
                       byrank.get((n,d),pure[n]))
            for n in range(maximum+1) for d in range(n+1)}
    return pure,byrank


def compare(maximum):
    pure,byrank=tables(maximum)

    @cache
    def marked_prefix(a,j):
        prefix=[]
        high=0
        for d in range(a+1):
            high=max(high,byrank[a,d]+BITS*j*d)
            prefix.append(min(pure[a]+BITS*j*d,high+BITS*d.bit_length()))
        return prefix

    def fixed_upper(a, data):
        b, odd_mass, hall_coeff, prime, types = data
        maxima = []
        for j,rank,qbound in types:
            if j>a:
                continue
            n=a-j
            marked = marked_prefix(a,j)
            relators = rank*(2*j+1-rank)//2
            common_coeff = upper_int(BITS*(n+odd_mass))
            kernel_coeff = BITS*n*rank + (common_coeff if hall_coeff is None
                                          else upper_int(BITS*hall_coeff))
            values = []
            for d in range(n+1):
                mark = marked[min(a,d+rank)] + common_coeff*d
                kernel = byrank[n,d]+kernel_coeff*d+BITS*n*relators
                values.append(min(mark,kernel))
            maxima.append(summed(values)+qbound)
        bound = summed(maxima)
        if prime:
            normal = pure[a]+upper_int(BITS*(a*odd_mass+1))
            general = [normal]
            for j,rank,qbound in types:
                if 1<=j<=a:
                    n=a-j
                    general.append(pure[n]+BITS*(n*n+3*n))
            bound=min(bound,summed(general))
        return bound

    at_m = [[] for _ in range(maximum+1)]
    for h in range(33,128,2):
        data = odd_part_data(h)
        b = data[0]
        for a in range(1,maximum-b+1):
            at_m[a+b].append((fixed_upper(a,data),a,h))

    active = []
    least_gap = None
    for m in range(1,maximum+1):
        active.extend(at_m[m])
        if m < 64:
            continue
        upper = summed([exponent for exponent,a,h in active])
        gap = higman(m)-4-F(upper,BITS)
        assert gap > 0, (m,gap)
        least_gap = gap if least_gap is None else min(least_gap,gap)
    assert maximum >= 101 and least_gap > 8
    print('Solvable odd parts 33 through 127 are below g(2^m)/16 from m=64 through', maximum)
    print('Least exponent gap', least_gap)


if __name__ == '__main__':
    compare(101)
