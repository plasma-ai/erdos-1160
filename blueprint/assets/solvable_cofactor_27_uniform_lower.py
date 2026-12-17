"""Verify the solvable odd-part-27 comparison for 26 <= m <= 64."""

from fractions import Fraction as F
from functools import cache
from math import prod

from cohomology_12288 import gl, higman_lower
from solvable_odd_parts_at_least_33 import (
    BITS, higman, odd_part_data, subgroup_census, summed, tables, upper_int,
)


def multiply(left, right):
    x,y,z = left
    u,v,w = right
    return ((x+(3 if y else 1)*u)%8,(y+v)%2,(z+w)%2)


IDENTITY = (0,0,0)


@cache
def generated(generators):
    members = {IDENTITY}
    pending = [IDENTITY]
    for x in pending:
        for y in generators:
            element = multiply(x,y)
            if element not in members:
                members.add(element)
                pending.append(element)
    return frozenset(members)


@cache
def order(element):
    x = element
    exponent = 1
    while x != IDENTITY:
        x = multiply(x,element)
        exponent += 1
    return exponent


def profiles(extra_factor=True):
    ambient = [(x,y,z) for x in range(8) for y in range(2)
               for z in range(2 if extra_factor else 1)]
    trivial = frozenset((IDENTITY,))
    pending = [(trivial, ())]
    seen = {trivial}
    by_order = {}
    for T, old_gens in pending:
        squares = tuple(sorted({multiply(x,x) for x in T}))
        phi = generated(squares)
        span = phi
        gens = []
        for x in sorted(T,key=order):
            if x in span:
                continue
            gens.append(x)
            span = generated((*squares,*gens))
        if span != T or len(T) != len(phi)*2**len(gens):
            raise AssertionError('The generators do not give a Frattini basis')
        by_order.setdefault(len(T).bit_length()-1,set()).add(tuple(order(x) for x in gens))
        for x in ambient:
            if x not in T:
                gens = (*old_gens,x)
                larger = generated(gens)
                if larger not in seen:
                    seen.add(larger)
                    pending.append((larger,gens))
    return by_order


def multiplicities(d, max_block):
    if max_block == 1:
        yield (d,)
        return
    for count in range(d//max_block+1):
        for smaller in multiplicities(d-count*max_block,max_block-1):
            yield (*smaller,count)


@cache
def unipotent(d,max_order):
    count = 0
    gl_size = gl(d)
    for mult in multiplicities(d,max_order):
        columns = sum(sum(mult[k:])**2 for k in range(max_order))
        semisimple = sum(value**2 for value in mult)
        centralizer = 2**(columns-semisimple)*prod(gl(rank) for rank in mult)
        count += gl_size//centralizer
    return (count-1).bit_length()


def comparator(m):
    ratios=[higman_lower(d,m-d) for d in range(2*m//3-2,2*m//3+3)]
    return max(higman(m),max((num//den).bit_length()-1 for num,den in ratios))


def absolute_gaps(maximum):
    _,rank_bounds = tables(maximum)
    profiles_by_j = profiles()
    nine_by_j = profiles(False)
    nine_types = [(j,max(rank,int(j==1)),BITS*(count+int(j<=1)-1).bit_length())
                  for j,(count,rank) in subgroup_census(True,0).items()]
    _,_,_,_,_,type_bounds = odd_part_data(27)
    C = F((84**256).bit_length(),512)
    C16 = upper_int(BITS*C)
    absolute_active = []
    for m in range(26,maximum+1):
        for a in range(1 if m==26 else m-5,m-4):
            weights = []
            for j,r,quotient in type_bounds:
                if j > a-6:
                    continue
                n=a-j
                c=min(r*(2*j-1-r)//2,3)
                for d in range(6,n+1):
                    w=n-d
                    costs = []
                    for orders in profiles_by_j[j]:
                        rank=len(orders)
                        R=rank*(rank+1)//2
                        total=R*n
                        for o in orders:
                            independent=unipotent(d,o)+d*w
                            centralizer = d*w + max((d-6)**2+18,(d*d+1)//2)
                            independent=min(independent,centralizer)
                            if j == 3 and rank == 3:
                                moving = max(unipotent(d-v,2)+v*v//2-4*v+12
                                             for v in range(6,d+1,2))
                                independent=min(independent,d*w+moving)
                            total+=independent
                        costs.append(total)
                    odd_action=upper_int(BITS*F(18*d,5))
                    kernel_bound=rank_bounds[n,d]+BITS*max(costs)+odd_action+quotient
                    sources=[rank_bounds[a,x]+BITS*(j*x+d*(n-d+min(d,x+c)))+C16*d+quotient
                             for x in range(1,min(a,d+r)+1)]
                    if sources:
                        weights.append(min(kernel_bound,summed(sources)))

            full=[rank_bounds[a,d]+BITS*(5*d+7) for d in range(1,a+1)]
            proper = []
            proper_C = upper_int(BITS*F((12**256).bit_length(),512))
            for j,orders in ((3,(4,4)),(4,(2,4))):
                if j>a:
                    continue
                n=a-j
                for d in range(n+1):
                    if d==0 and n>0:
                        continue
                    w=n-d
                    bound = rank_bounds[n,d]+BITS*(d+2*d*w+3*n+
                                                     sum(unipotent(d,o) for o in orders))
                    sources = [rank_bounds[a,x]+BITS*(j*x+d*(n-d+min(d,x+1)))+proper_C*d
                               for x in range(1,min(a,d+2)+1)]
                    if sources:
                        proper.append(min(bound,summed(sources)))
            # A nontrivial proper kernel of the full odd action lifts to a
            # normal odd subgroup of order 3 or 9.
            central_nine=[rank_bounds[a,d]+BITS*(5*d+12)
                          for d in range(1,a+1)]
            central_nine.extend(rank_bounds[a-1,d]+BITS*((a-1)*d+4*(d+1)+24)-BITS*d*d//2
                                for d in range(a))
            central_three=[rank_bounds[a,d]+BITS*(5*d+6)
                           for d in range(1,a+1)]
            for j,r,quotient in nine_types:
                if j>a:
                    continue
                n=a-j
                for d in range(n+1):
                    if d==0 and n>0:
                        continue
                    w=n-d
                    weight = max(len(orders)*(d*w+1)+len(orders)*(len(orders)+1)//2*n+
                                 sum(unipotent(d,o) for o in orders)
                                 for orders in nine_by_j[j])
                    central_three.append(rank_bounds[n,d]+quotient+
                                         upper_int(BITS*F(17*d,5))+BITS*(weight+5))
            absolute_active.append(summed(weights+full+proper+central_nine+central_three))
        yield m, comparator(m) - F(summed(absolute_active), BITS)


def compare(maximum):
    minimum, exponent = min((gap, m) for m, gap in absolute_gaps(maximum))
    if minimum <= 90:
        raise AssertionError(f'The absolute odd-part-27 gap at m={exponent} is at most 90 bits')
    print(f'All odd-part-27 groups contribute below g(2^m)/2^90 for m=26..{maximum}.')
    print(f'Smallest logarithmic gap is {minimum} at m={exponent}.')


if __name__ == '__main__':
    compare(64)
