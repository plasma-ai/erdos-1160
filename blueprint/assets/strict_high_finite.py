"""Exact finite profile bounds for strict nonsaturation at high rank."""

from functools import cache
from math import comb
import sys

from cofactor_three_all_ordinary import flag_gain, map_strata


def ceil_log(value):
    return (value-1).bit_length()


@cache
def order_choices(rank, excess):
    return ceil_log(comb(rank+excess-1, excess))


@cache
def flag_choices(h):
    counts = [1]
    for possible in range(1, h+1):
        orders = [1]
        for chosen in range(1, possible+1):
            orders.append(orders[-1]*(possible+1-chosen))
        extended = [0]*(len(counts)+possible)
        for width, value in enumerate(counts):
            if value:
                for increment in range(1, possible+1):
                    extended[width+increment] += value*orders[increment]
        counts = extended
    return tuple(ceil_log(value) if value else -1 for value in counts)


def higman_twice_floor(m):
    return (4*m**3-24*m*m+12*m-108)//27


@cache
def map_bound(d, h, width):
    exterior = comb(d, 2)
    return max(
        (width-count)*(exterior-width)
        +(count-rank_two)*(cap*(2*d-2*cap-1)+5)
        +rank_two*(2*d-3+5)+2+union
        for half_rank, count, rank_two, union in map_strata(h, width)
        for cap in (min(half_rank, d//2),)
    )


def depth_bound(s, d, u, v, t):
    if not t:
        return 0
    coefficient = s*u-comb(d-s, 2)
    denominator = 2*s*u
    numerator = u*u-v*v-3*t-2*v+2
    left = (t+s-1)//s
    middle = 1+numerator//denominator
    points = (left, t, max(left,min(t,middle)), max(left,min(t,middle+1)))
    return max(min(s*numerator+2*coefficient*b,
                   2*(s*s*u+coefficient)*b-2*s*s*u) for b in points)


def narrow_data(n, d, s, width, delta, e, depth):
    ranks = order_choices(d, delta)+order_choices(width, e)+flag_choices(s-1)[width]
    if depth:
        ranks += (8*(depth-1)+4)//5+depth*(1+ceil_log(s*max(width,depth)))
    return ranks+5*ceil_log(n+1)


def multiplicity(d, s, width, delta):
    outside = d-s
    free = max(0, outside-delta)
    linear = max(0, d+outside-s*width)
    return max(0, free*free-(linear*linear//4))


def order_screen(n):
    upper = -10**20
    worst = None
    work = 0
    data = (2*n+2)*ceil_log(n)+4*n
    for d in range((5*n+7)//8, n):
        w = n-d
        weight = d*d+2*d*w+26
        limit = higman_twice_floor(n+3)-2*n-weight-4
        crude = n*d*w+2*ceil_log(n+1)
        if crude <= limit:
            continue
        exterior = comb(d, 2)
        leading = (d*d*w+4*d*d+8*d*w+32*n+n*n-d*d+2*data)*8+9*w*w
        unit = 8*(2*d-n)*n
        first_large = max(4, (leading-8*limit+unit-1)//unit)
        for h in range(4, min(first_large,d,w+1)):
            s = h+1
            for width in range(h, min(w,comb(h,2)-1)+1):
                maps = map_bound(d,h,width)
                selected = s*width-comb(h,2)-flag_gain(h,width)
                deep = w-width
                ordinary = maps+(exterior-width)*deep+selected*deep+s*comb(deep,2)
                if 2*ordinary+n*n-d*d+2*data <= limit:
                    continue
                for delta in range(deep+1):
                    u = w-delta
                    saving = max(0, multiplicity(d,s,width,delta)-4-2*ceil_log(n+1))
                    for e in range(min(comb(delta,2),u-width)+1):
                        depth = u-width-e
                        power = d*w-delta+width*depth+(width-1)*e+comb(depth,2)
                        ordinary = maps+(exterior-width)*(u-width)+selected*depth+s*comb(depth,2)+power
                        joint = ((d*d+d)*u-2*width*width-2*e+2*comb(depth,2)
                                 +2*(d-1)*delta+depth_bound(s,d,u,width+e,depth))
                        cost = narrow_data(n,d,s,width,delta,e,depth)
                        excess = min(2*ordinary,joint-2*saving)+2*cost-limit
                        work += 1
                        if excess > upper:
                            upper, worst = excess, (d,h,width,delta,e,depth)
    return upper, worst, work


def verify(first=95, last=264):
    profiles = 0
    worst = None
    for n in range(first,last+1):
        excess, profile, tested = order_screen(n)
        allowed_excess = 90 if n == 95 else 0
        if excess > allowed_excess:
            raise ArithmeticError((n, excess, profile))
        profiles += tested
        if profile is not None and (worst is None or excess > worst[0]):
            worst = excess, n, profile
    return profiles, worst


if __name__ == '__main__':
    profiles, worst = verify(*map(int,sys.argv[1:]))
    print(f'Checked {profiles:,} fine profiles. Worst doubled excess: {worst}.')
