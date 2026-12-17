"""Try a simultaneous breadth and map bound for smaller high-rank orders."""

import sys
from functools import cache
from math import comb, factorial, prod

from cofactor_three_all_ordinary import flag_gain, map_strata
from strict_high_finite import (
    ceil_log,
    depth_bound,
    flag_choices,
    higman_twice_floor,
    multiplicity,
    narrow_data,
)



def bounded_integers(left, right, *candidates):
    return (max(left, min(right, item)) for item in (left, right, *candidates))


def conditioned_map(s, width, summand, map_delta):
    rate = s*width
    switch = -map_delta//rate
    vertex = summand-rate//2
    return max(
        min(-rate*q, map_delta)-(summand-q)**2
        for q in bounded_integers(0, summand, switch, switch+1, vertex-1, vertex)
    )


@cache
def depth_tail(s, pairs, elementary, current, remaining):
    power_reduction = comb(current, 2)
    if not elementary:
        power_reduction -= (current-1)**2//4
    if not remaining:
        return -power_reduction
    return max(
        (s*current-defining)*(remaining-following)
        + min(
            s*b*(current+following-b+1),
            (s*current-defining)*following,
        )-pairs*b
        + depth_tail(s, pairs, elementary, following, remaining-following)
        - power_reduction
        for following in range(1, min(remaining, s*current)+1)
        for defining in (following if elementary else 1,)
        for b in range((following+s-1)//s, min(current, following)+1)
    )


def exact_core_cost(d, s, width, defect, second, depth, map_delta, selected):
    outside = d-s
    summand = max(0, outside-defect)
    coordinate_cost = 2+ceil_log((outside-summand+1)*(outside+1))
    core_pairs = comb(outside, 2)
    elementary = defect <= 1
    best = None
    for following in range(1, min(s*second, depth)+1):
        defining = following if elementary else 1
        if defining > selected:
            continue
        deeper = (
            (selected-defining)*(depth-following)
            + depth_tail(s, core_pairs, elementary, following, depth-following)
        )
        for b in range((following+s-1)//s, min(second, following)+1):
            if elementary and b == 1 and following > 2:
                continue
            conditional = map_delta+core_pairs*b
            multiplicity = conditioned_map(s, width, summand, conditional)
            leading = min(s*b*(width+following-b+1), (s*width-defining)*following)
            cost = deeper+leading-core_pairs*b+min(0, conditional, multiplicity+coordinate_cost)
            best = cost if best is None else max(best, cost)
    return best

@cache
def binary_gaussian(d, dimension):
    return prod((1 << (d-i))-1 for i in range(dimension))//prod(
        (1 << (dimension-i))-1 for i in range(dimension)
    )


@cache
def isotropic_subspaces(d, h, half_rank):
    radical = d-2*half_rank
    total = 0
    for projected in range(max(0,h-radical), min(h,half_rank)+1):
        intersection = h-projected
        quotient = prod((1 << (2*half_rank-i))-(1 << i) for i in range(projected))//prod(
            (1 << projected)-(1 << i) for i in range(projected)
        )
        total += binary_gaussian(radical,intersection)*quotient << (projected*(radical-intersection))
    return total


@cache
def map_bound(d, h, width):
    pairs = comb(d, 2)
    baseline = max(
        (width-count)*(pairs-width)
        +(count-rank_two)*(cap*(2*d-2*cap-1)+2)
        +rank_two*(2*d-3+1)+2+union
        for half_rank,count,rank_two,union in map_strata(h,width)
        for cap in (min(half_rank,d//2),)
    )
    denominator = binary_gaussian(d,h)
    isotropy = tuple(isotropic_subspaces(d,h,a) for a in range(1,d//2+1))
    for cap in range(1,min(h-2,len(isotropy)-1)+1):
        high = max(isotropy[cap:])
        low = max(isotropy[1:],default=0)
        strata = []
        for dimension in range(width+1):
            high_cover = ((1 << width)-(1 << dimension))*high
            for rank_two in range(dimension+1) if cap > 1 else (dimension,):
                low_cover = (((1 << rank_two)-1)*max(isotropy)
                             +((1 << dimension)-(1 << rank_two))*low)
                if high_cover+low_cover >= denominator:
                    strata.append(
                        (width-dimension)*(pairs-width)+2
                        +(dimension-rank_two)*(cap*(2*d-2*cap-1)+2)
                        +rank_two*(2*d-2)
                        -(factorial(rank_two)*factorial(dimension-rank_two)).bit_length()+1
                    )
                    break
        if strata:
            baseline = min(baseline,max(strata)+ceil_log(len(strata)))
    return baseline


@cache
def canonical_flag_choices(h):
    counts = [1]
    for possible in range(1,h+1):
        extended = [0]*(len(counts)+possible)
        for width,value in enumerate(counts):
            if value:
                for increment in range(1,possible+1):
                    extended[width+increment] += value*comb(possible,increment)
        counts = extended
    return tuple(ceil_log(value) if value else -1 for value in counts)


def coordinate_adjustment(free, coefficient, map_delta):
    kink = (-map_delta)//coefficient
    vertex = (2*free-coefficient)//2
    candidates = [0,free,kink,kink+1,vertex,vertex+1]
    return max(
        min(-coefficient*q,map_delta)-(free-q)**2
        for q in candidates if 0 <= q <= free
    )


def normalized_breadth(n, d, s, width, delta, e, depth, maps):
    u = n-d-delta
    v = width+e
    outside_pairs = comb(d-s,2)
    free = max(0,d-s-delta)
    map_base = maps-(comb(d,2)-width)*width
    coefficient = s*width
    best = -10**20
    bounds = range(1,depth+1) if depth else (0,)
    for first in bounds:
        numerator = u*u-v*v-3*depth-first*(first-1)-2*(v-1)*first
        if numerator < 0:
            continue
        slope = s*u-outside_pairs
        denominator = 2*s*u
        lo = max(first,(depth+s-1)//s)
        mid = first+numerator//denominator
        candidates = (lo,depth,max(lo,min(depth,mid)),max(lo,min(depth,mid+1)))
        twice_x = max(min(s*numerator+2*slope*b,
                          2*(s*s*u+slope)*b-2*s*s*u*first) for b in candidates)
        map_delta = min(0,map_base+outside_pairs*first)
        correction = coordinate_adjustment(free,coefficient,map_delta)
        best = max(best,twice_x+2*correction)
    return best+2*(2+2*ceil_log(n+1))


def order_screen(n):
    depth_tail.cache_clear()
    upper = -10**20
    worst = None
    work = 0
    data = (2*n+2)*ceil_log(n)+4*n
    rounding = 20*n+100
    count_units = 0
    profile_cost = 5*ceil_log(n+1)
    for d in range((5*n+7)//8,n):
        w = n-d
        weight = d*d+2*d*w+26
        limit = higman_twice_floor(n+3)-2*n-weight-4
        if n*d*w+2*ceil_log(n+1) <= limit:
            continue
        exterior = comb(d,2)
        leading = (d*d*w+4*d*d+8*d*w+32*n+n*n-d*d+2*data)*8+9*w*w
        unit = 8*(2*d-n)*n
        first_large = max(4,(leading-8*limit+unit-1)//unit)
        for h in range(4,min(first_large,d,w+1)):
            s = h+1
            for width in range(h,min(w,comb(h,2)-1)+1):
                maps = map_bound(d,h,width)
                selected = s*width-comb(h,2)-flag_gain(h,width)
                deep = w-width
                ordinary = maps+(exterior-width)*deep+selected*deep+s*comb(deep,2)
                if 2*ordinary+n*n-d*d+2*data <= limit:
                    continue
                for delta in range(deep+1):
                    u = w-delta
                    saving = max(0,multiplicity(d,s,width,delta)-4-2*ceil_log(n+1))
                    for e in range(min(comb(delta,2),u-width)+1):
                        depth = u-width-e
                        power = d*w-delta+width*depth+(width-1)*e+comb(depth,2)
                        defining_saving = (comb(depth+1,2)+delta)//(delta+1)
                        ordinary = maps+(exterior-width)*(u-width)+selected*depth+s*comb(depth,2)+power-defining_saving
                        joint_base = ((d*d+d)*u-2*width*width-2*e+2*comb(depth,2)
                                      +2*(d-1)*delta)
                        joint = joint_base+depth_bound(s,d,u,width+e,depth)
                        cost = (narrow_data(n,d,s,width,delta,e,depth)
                                -flag_choices(h)[width]+canonical_flag_choices(h)[width])
                        excess = min(2*ordinary,joint-2*saving)+2*cost-limit
                        if excess > 0:
                            normalized = normalized_breadth(n,d,s,width,delta,e,depth,maps)
                            excess = min(excess,joint_base+normalized+2*cost-limit)
                        if excess > 0 and depth:
                            exact = exact_core_cost(d,s,width,delta,width+e,depth,
                                                    maps-width*(exterior-width),selected)
                            if exact is None:
                                continue
                            excess = min(excess,joint_base+2*(exact+cost)-limit)
                        work += 1
                        ceiling = (excess+1)//2-profile_cost
                        count_units += 1 << max(0,rounding+ceiling)
                        if excess > upper:
                            upper, worst = excess, (d,h,width,delta,e,depth)
    return upper,worst,work,ceil_log(max(1,count_units))-rounding


if __name__ == '__main__':
    first,last = map(int,sys.argv[1:]) if len(sys.argv) > 1 else (43,99)
    checks = 0
    worst = None
    for n in range(first,last+1):
        excess,profile,work,aggregate = order_screen(n)
        assert aggregate <= 1, (n,aggregate,excess,profile)
        checks += work
        point = aggregate,n
        worst = point if worst is None else max(worst,point)
    print(f'Checked {checks:,} fine profiles. Largest aggregate excess bound: {worst}.')
