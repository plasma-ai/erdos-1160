"""Exact mixed-order upper bounds for the remaining m=15 cases."""

from contextlib import redirect_stdout
from functools import cache
from io import StringIO
from itertools import product
from math import isqrt, log2, prod

from cohomology_12288 import gl, prime_part
from mixed_16384 import ROWS, actions, count_by_rank, mixed_bounds
from odd_parts_16384 import bounds as old_odd
from tensor_kernel_bounds import kernel_bound

with redirect_stdout(StringIO()):
    from order_comparison_8192 import bounds as earliest_bounds


MIXED_ORDERS = (
    16896,17408,17920,18432,19200,19456,19968,20480,21504,21632,22528,
    23040,23552,24000,25344,25600,25920,26112,26624,26880,27648,28160,
    28224,28672,28800,29184,29696,29952,30720,30976,31744,
)


@cache
def factors(n):
    result = []
    for p in range(2,isqrt(n)+1):
        exponent = 0
        while n%p == 0:
            n //= p
            exponent += 1
        if exponent:
            result.append((p,exponent))
    if n>1:
        result.append((n,1))
    return tuple(result)


def divisors(n):
    return sorted({d for i in range(1,isqrt(n)+1) if n%i==0 for d in (i,n//i)})


def group_bound(n):
    if n in earliest_bounds:
        return earliest_bounds[n]
    if n in old_odd:
        return old_odd[n]
    if n in previous_bounds:
        return previous_bounds[n]
    if n.bit_count()==1 and n>=2048:
        exponent = n.bit_length()-1
        return sum(kernel_bound(exponent,d) for d in range(1,exponent+1))
    actual = ROWS[n-1][:2]
    assert min(actual)>=0,n
    return sum(actual)


def kernels(exponent,rank):
    return kernel_bound(exponent,rank) if exponent>=11 else count_by_rank(exponent,rank)


def auto_profiles(prime,exponent):
    for rank in range(1,exponent+1):
        count = 1 if rank in (1,exponent) else group_bound(prime**exponent)
        yield prime**(rank*(exponent-rank))*gl(rank,prime), count


def degree(prime):
    return next(d for d in range(1,prime) if pow(2,d,prime)==1)


def cohomology_bound(quotient,odd_kernel):
    return prod(p**(a*(prime_exp*(prime_exp+1)//2))
                for p,a in factors(odd_kernel) for q,prime_exp in factors(quotient) if p==q)


def nontrivial(exponent, odd_factors, moving_min, generators, relations):
    total = 0
    for rank in range(moving_min,exponent+1):
        best = 0
        for moving in range(moving_min,rank+1):
            fixed = rank-moving
            centralizer = fixed**2 + moving**2//moving_min
            centralizer += (fixed+moving//moving_min)*(exponent-rank)
            best = max(best, generators*centralizer + relations*(exponent-moving))
        total += kernels(exponent,rank)*actions(rank,odd_factors)*2**best
    return total


def small_odd_bound(n, two, odd):
    copies, outer_two, generator_cap = {9:(2,16,2), 15:(1,8,2), 27:(5,32,3)}[odd]
    odd_factors = factors(odd)
    result = copies * sum(kernels(two,d)*(actions(d,odd_factors)+outer_two**d)
                          for d in range(1,two+1))
    for j in range(1,min(two,outer_two.bit_length()-1)+1):
        generators = min(j,generator_cap)
        relations = generators*(generators+1)//2 + generators*(j-generators)
        result += copies*outer_two**generators*nontrivial(two-j,odd_factors,2,generators,relations)
    if odd==27:
        result += nontrivial(two-3,((3,2),),2,2,12)
        result += nontrivial(two-4,((3,2),),2,3,18)
        quotient_order = n//9
        result += group_bound(quotient_order)*48**(quotient_order.bit_length()-1)*9
    return result


def solvable_bound(n):
    two = (n&-n).bit_length()-1
    odd = n>>two
    if odd in (9,15,27):
        return small_odd_bound(n,two,odd)
    total = 0
    for a in divisors(odd):
        if a==1:
            continue
        a_factors = factors(a)
        odd_quotient = odd//a
        odd_gen = sum(v for _,v in factors(odd_quotient))
        moving_min = min(degree(p) for p,_ in a_factors)
        for profile in product(*(auto_profiles(p,k) for p,k in a_factors)):
            outer_order = prod(x for x,_ in profile)
            count_a = prod(x for _,x in profile)
            if outer_order%odd_quotient:
                continue
            outer_two = prime_part(outer_order,2)
            ext = cohomology_bound(odd_quotient,a)
            if odd_quotient==1:
                trivial = sum(kernels(two,d)*outer_two**d for d in range(1,two+1))
            else:
                trivial = group_bound(n//a)*outer_two**two*outer_order**odd_gen*ext
            nontrivial_total = 0
            for j in range(min(two,outer_two.bit_length()-1)+1):
                generators = j+odd_gen
                relations = generators*(generators+1)//2
                choices_t = outer_two**j*outer_order**odd_gen
                nontrivial_total += choices_t*ext*nontrivial(two-j,a_factors,moving_min,generators,relations)
            total += count_a*(trivial+nontrivial_total)
    return total


def simple_extension(radical_order, odd_generator, relations):
    # The only non-2 part possible here is a single factor 3, with odd generator of order 5.
    if radical_order.bit_count()==1:
        exponent = radical_order.bit_length()-1
        return sum(kernels(exponent,d)*actions(d,((odd_generator,1),))*radical_order**(d+relations)
                   for d in range(1,exponent+1))
    assert odd_generator==5
    twopart = (radical_order&-radical_order).bit_length()-1
    return group_bound(radical_order)*actions(twopart,((5,1),))*radical_order**(
        radical_order.bit_length()-1+relations)


def nonsolvable_bound(n):
    current = ROWS[n-1][0]
    if current>=0:
        return current
    assert n in (23040,30720)
    if n==30720:
        return simple_extension(n//60,3,2)+simple_extension(n//120,5,4)
    result = simple_extension(n//60,5,2)+simple_extension(n//120,5,4)
    for index,copies in ((1,1),(2,3),(4,1)):
        radical = n//(360*index)
        exponent = radical.bit_length()-1
        result += copies*group_bound(radical)*radical**(2*exponent+5)
    return result


previous_bounds = mixed_bounds()


def other_bounds():
    return {n:solvable_bound(n)+nonsolvable_bound(n) for n in MIXED_ORDERS}


if __name__ == '__main__':
    for n,value in other_bounds().items():
        print(n,round(log2(value),4),flush=True)
        assert value < 2**156
