"""Verify the finite solvable comparison for all odd parts at least 33."""

from fractions import Fraction as F
from functools import cache
from math import factorial, prod
from pathlib import Path

from middle_solvable_rank_split import BITS, compare as compare_shells, higman, kernel_bounds, summed, upper_int
import middle_solvable_shells
from middle_solvable_shells import shell_bound, small_even_high_shell

ROOT = Path(__file__).resolve().parent
ASSETS = Path(middle_solvable_shells.__file__).resolve().parent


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


@cache
def subgroup_census(semilinear, exponent):
    x_size = 8 if semilinear else 2
    y_size = 2 if semilinear else 1
    z_size = 1 << exponent
    elements = [(x,y,z) for x in range(x_size) for y in range(y_size)
                for z in range(z_size)]
    identity = (0,0,0)

    def multiply(left,right):
        x,y,z = left
        u,v,w = right
        return ((x+(3 if y else 1)*u)%x_size,(y+v)%y_size,(z+w)%z_size)

    def generated(generators):
        members = {identity}
        pending = [identity]
        for x in pending:
            for generator in generators:
                y = multiply(x,generator)
                if y not in members:
                    members.add(y)
                    pending.append(y)
        return frozenset(members)

    done = {frozenset((identity,))}
    pending = [(frozenset((identity,)),())]
    results = {}
    for subgroup,generators in pending:
        j = len(subgroup).bit_length()-1
        frattini = generated(tuple({multiply(x,x) for x in subgroup}))
        rank = j-(len(frattini).bit_length()-1)
        count,high_rank = results.get(j,(0,0))
        results[j] = count+1,max(rank,high_rank)
        for element in elements:
            if element not in subgroup:
                enlarged_generators = (*generators,element)
                enlarged = generated(enlarged_generators)
                if enlarged not in done:
                    done.add(enlarged)
                    pending.append((enlarged,enlarged_generators))
    return results


def nine_times_prime_quotients(p):
    exponent = two_valuation(p-1)
    cyclic = subgroup_census(False,exponent)
    semilinear = subgroup_census(True,exponent)
    results = {}
    extra = 3 if p % 3 == 1 else 0
    for j in semilinear:
        count,rank = semilinear[j]
        second_count,second_rank = cyclic.get(j,(0,0))
        results[j] = count+(1+extra)*second_count,max(rank,second_rank)
    return results


def prime_power_quotients(p,e,j):
    candidates = []
    ranks = []
    weight = odd_weight(p)
    for f in range(1,e+1):
        for d in range(1,f+1):
            odd = e-f
            if odd > d*(d-1)//2:
                continue
            j_cap = sum(two_valuation(p**i-1) for i in range(1,d+1))
            if j > j_cap:
                continue
            permutation_count = factorial(d if p % 4 == 1 else d//2)
            rank = min(j,d+two_valuation(permutation_count),j-(j>d))
            ranks.append(rank)
            # With T at its maximal ambient order, one Sylow type suffices.
            two_subgroup = j_cap*rank if j < j_cap else 0
            fitting = F(f*d*(f-d),2)
            p_generators = odd*f*d
            cohomology = f*odd*(odd+1)//2
            candidates.append(upper_int(BITS*(two_subgroup+
                                              (fitting+p_generators+cohomology)*weight)))
    return (summed(candidates),max(ranks)) if candidates else None


def odd_part_data(h):
    factors = factorization(h)
    weights = [odd_weight(p) for p,_ in factors]
    b = h.bit_length()
    odd_mass = sum(w*e for w,(_,e) in zip(weights,factors))
    limit = sum(two_valuation(p**i-1) for p,e in factors for i in range(1,e+1))
    sum_ranks = sum(e for _,e in factors)
    rank_cap = sum(e+two_valuation(factorial(e if p % 4 == 1 else e//2))
                   for p,e in factors)
    prime = len(factors)==1 and factors[0][1]==1
    squarefree = all(e==1 for _,e in factors)
    hall_coeff = (sum(e*sylow_weight(p) for p,e in factors)
                  if squarefree or tower_exists(factors) else None)
    explicit = (nine_times_prime_quotients(factors[1][0])
                if h < 128 and len(factors)==2 and factors[0]==(3,2) and factors[1][1]==1
                else None)
    types = []
    for j in range(limit+1):
        rank = min(j,rank_cap,j-(j>sum_ranks))
        qbound = upper_int(BITS*quotient_upper(j,factors,weights))
        if squarefree:
            census = squarefree_quotients(j,h,factors)
            if census == 0:
                continue
            qbound = min(qbound,BITS*(census-1).bit_length())
        if len(factors)==1 and factors[0][1]>1:
            specialized = prime_power_quotients(*factors[0],j)
            if specialized is None:
                continue
            specialized_q,bounded_rank = specialized
            qbound = min(qbound,specialized_q)
            rank = min(rank,bounded_rank)
        if explicit is not None:
            if j not in explicit:
                continue
            census,capped_rank = explicit[j]
            rank = min(rank,capped_rank)
            qbound = min(qbound,BITS*(census-1).bit_length())
        if prime:
            qbound = 0
        types.append((j,rank,qbound))
    return h, b, odd_mass, hall_coeff, prime, types


def tables(maximum):
    bounds=kernel_bounds()
    for line in (ASSETS/'unweighted_map_depth_finite_kernels.tsv').read_text().splitlines():
        n,e,*rest=map(int,line.split())
        bounds[n]=min(bounds[n],F(e,4))
    pure=[]
    for n in range(maximum+1):
        elementary=F(n**3,8)+n.bit_length()
        pure.append(upper_int(BITS*min(bounds.get(n,elementary),elementary)))
    byrank={}
    for row in (ASSETS/'equivariant_tower_rank_dp_20_98.tsv').read_text().splitlines():
        n,d,e=map(int,row.split())
        byrank[n,d] = BITS*e//4
    for row in (ROOT/'ordinary_defined_ranks_19_63.tsv').read_text().splitlines():
        n,d,e,*_ = map(int,row.split())
        if n <= maximum:
            byrank[n,d] = min(BITS*e//4, byrank.get((n,d),pure[n]))
    for row in (ROOT/'small_kernel_rank_ceiling_1_26.tsv').read_text().splitlines():
        n,d,e = map(int,row.split())
        if n <= maximum:
            byrank[n,d] = min(BITS*e, byrank.get((n,d),pure[n]))
    byrank={(n,d): min(pure[n], BITS*n*d*(n-d)//2,
                       byrank.get((n,d),pure[n]))
            for n in range(maximum+1) for d in range(n+1)}
    for n in range(1,min(63,maximum)+1):
        pure[n]=min(pure[n],summed([byrank[n,d] for d in range(1,n+1)]))
    return pure,byrank


def fixed_bounds(maximum, lower_odd, upper_odd, first, excluded=()):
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
        h, b, odd_mass, hall_coeff, prime, types = data
        maxima = []
        normalizer = h in (21,45,63,75,81,99,117)
        for j,rank,qbound in types:
            if j>a:
                continue
            n=a-j
            marked = marked_prefix(a,j)
            relators = rank*(2*j+1-rank)//2
            coinvariant_loss = relators - rank
            if h == 21:
                relators = min(relators,3)
                coinvariant_loss = min(coinvariant_loss,1)
            if h in (45,63,99,117):
                relators = min(relators,6)
                coinvariant_loss = min(coinvariant_loss,3 if h in (63,99) else 4)
            if h == 75:
                relators = min(relators,10)
                coinvariant_loss = min(coinvariant_loss,8)
            if h == 81:
                relators = min(relators,15)
                coinvariant_loss = min(coinvariant_loss,13)
            common_coeff = upper_int(BITS*(n+odd_mass))
            type_weight = F(((3*(h+1))**256).bit_length(),512)
            mark_coeff = upper_int(BITS*(n+type_weight))
            kernel_coeff = BITS*n*rank + (common_coeff if hall_coeff is None
                                          else upper_int(BITS*hall_coeff))
            values = []
            for d in range(2 if normalizer else 0,n+1):
                sylow_limit = min(a,d+rank)
                mark = marked[sylow_limit] + mark_coeff*d
                if (h<=127 and not prime) or h in (135,147,165,175,189,225,243,245,275,297,315,343,351,375,405,441):
                    mark_constant = mark_coeff*d
                    upper_mark = max(byrank[a,source]+BITS*j*source+
                                     min(mark_constant,mark_constant+BITS*d*(
                                         source+coinvariant_loss-d))
                                     for source in range(sylow_limit+1))
                    mark = min(mark,upper_mark+BITS*sylow_limit.bit_length())
                kernel = byrank[n,d]+kernel_coeff*d+BITS*n*relators
                if normalizer and d>=6:
                    kernel -= BITS*rank*(4*d-6)
                values.append(min(mark,kernel))
            if values:
                maxima.append(summed(values)+qbound)
        if h == 21:
            action_terms=[byrank[a,d]+BITS*2*d for d in range(1,a+1)]
            maxima.append(summed(action_terms)+BITS)
        if h in (45,63,99,117):
            q=h//9
            aut_rank=two_valuation(q-1)+4
            hall_types = 18 if q % 3 == 1 else 2
            action_terms=[byrank[a,d]+BITS*aut_rank*d for d in range(1,a+1)]
            maxima.append(summed(action_terms)+BITS*(hall_types-1).bit_length())
        if h in (75,81):
            action_limit, fitting_count = (6,1) if h==75 else (9,15)
            action_terms = [byrank[a,d]+BITS*action_limit*d for d in range(1,a+1)]
            maxima.append(summed(action_terms)+BITS*fitting_count)
            factor_count = 14 if h==75 else 27
            odd_normal = [byrank[a,d]+BITS*(6*d+1) for d in range(1,a+1)]
            odd_nonnormal = [byrank[a-1,d]+BITS*((a-1)*d+5*(d+1)+13)-BITS*d*d//2
                             for d in range(a)]
            maxima.append(summed(odd_normal+odd_nonnormal)+BITS*factor_count)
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
    for h in range(lower_odd,upper_odd+1,2):
        if h in excluded:
            continue
        data = odd_part_data(h)
        b = data[1]
        for a in range(1,maximum-b+1):
            at_m[a+b].append((fixed_upper(a,data),a,h))

    active = []
    bounds = {}
    for m in range(1,maximum+1):
        active.extend(at_m[m])
        if m >= first:
            bounds[m] = F(summed([exponent for exponent,a,h in active]),BITS)
    return bounds


def compare_fixed(maximum, lower_odd, upper_odd, first, excluded=(), comparator=higman):
    bounds = fixed_bounds(maximum,lower_odd,upper_odd,first,excluded)
    least = min(comparator(m)-4-exponent for m,exponent in bounds.items())
    assert least > 0, (lower_odd,upper_odd,least)
    print(f'Odd parts {lower_odd} through {upper_odd}, m={first}..{maximum}, least gap {least}')
    return least


def direct_high_shell(m,pure):
    first_even = 3 if m <= 34 else 1
    upper = [upper_int(BITS*(shell_bound(a,b,F(pure[a],BITS))+b-2))
             for a in range(first_even,m-11) for b in range(12,m-a+1)]
    if first_even == 3:
        upper.extend(upper_int(BITS*exponent) for exponent in (
            small_even_high_shell(m,2), higman(m-1)+10+F(8*(m-1),5)))
    return F(summed(upper),BITS)


def large_odd_bounds(maximum,first):
    """Return absolute upper exponents for all solvable odd parts at least 33."""
    pure,_ = tables(maximum)
    bands = [fixed_bounds(maximum,lower,upper,first)
             for lower,upper in ((33,127),(129,511),(513,2047))]
    return {m: F(summed([int(BITS*band[m]) for band in bands]
                        + [int(BITS*direct_high_shell(m,pure))]),BITS)
            for m in range(first,maximum+1)}


def main():
    assert compare_fixed(64,33,127,26) > 8
    assert compare_fixed(64,129,511,26) > 33
    assert compare_fixed(64,513,2047,26) > 123
    bounds = kernel_bounds()
    pure,_ = tables(64)
    for n in range(1,65):
        if n in bounds:
            bounds[n]=min(bounds[n],F(pure[n],BITS))
    remaining = compare_shells(bounds)
    assert all(remaining[m] < 12 for m in range(26,65))
    print('Odd parts at least 2049 contribute below g(2^m)/4 for m=26..64.')
    assert 3*F(1,16)+F(1,4)<F(1,2)

    # In this early range the simple shell bound gives a better fraction.
    for m in range(27,35):
        assert higman(m)-direct_high_shell(m,pure)>44
    assert sum(F(1,2**gap) for gap in (12,37,127,44))<F(1,2048)
    print('The aggregate for odd parts at least 33 is below g(2^m)/2048 for m=27..34.')


if __name__ == '__main__':
    main()
