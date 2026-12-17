"""Bound extensions by the full last lower central layer of the binary kernel."""

from functools import cache
from math import comb, log2
from pathlib import Path
import sys

assets = Path(__file__).resolve().parent / "assets"
sys.path.insert(0, str(assets))
from cohomology_12288 import gl, higman_lower
from elementary_central_burnside import partitions
from main_order_49152 import tighter_profiles
from s3_early_bridge import abelian_seed, class_two_count, flag_count, module_automorphisms
from tensor_kernel_bounds import tensor_extension_exponent


@cache
def cohom(n, d, k, c, v):
    bound = tensor_extension_exponent(n, d, k, c, v)
    slack = n-d-k
    if c >= 3 and v in (1,2):
        start = max(v+c-2, (k+slack//2)//(1+slack//2))
        correction = max((r if v==1 else 4*r-5)+(slack-1)*(k-r) for r in range(start,k+1))
        bound = min(bound, comb(d+1,2)+comb(slack,2)+correction)
    return bound


@cache
def spectrum(n, d, k, c, v, a, j):
    f = d - 2*a
    h0 = f*(f+1)//2 + a*a
    h1 = f*a + a*(a+1)//2
    t = j*(f-j) + comb(a, 2)
    loss = n-d-k+v
    maximum = cohom(n,d,k,c,v)
    points = []
    for stolen in range(min(h1,loss//2)+1):
        fixed_loss = loss-2*stolen
        min_t = max(0, t-fixed_loss)
        min_h0 = max(0, h0-fixed_loss, 2*min_t)
        min_h1 = h1-stolen
        if min_h0 + 2*min_h1 > maximum:
            continue
        max_h1 = (maximum-min_h0)//2
        points.extend(((maximum-2*min_h1, min_h1, min_t),
                       (maximum-2*max_h1, max_h1, min_t)))
    return points


@cache
def cost(n, d, k, c, v, a, j, b, h, e):
    f = d-2*a
    return max(((h-e)*fixed + b*moving + (h-2*e)*(f-2*j+1-t)
                for fixed, moving, t in spectrum(n,d,k,c,v,a,j)), default=-1)


@cache
def factor(n,d,k,c,v,a,j,width,rank_limit):
    elementary = cost(n,d,k,c,v,a,j,0,1,0)
    if elementary < 0:
        return 0
    s = n-d-k
    other = max(elementary, (cost(n,d,k,c,v,a,j,1,0,0)+1)//2)
    result = 0
    for p in partitions(width):
        r = len(p)
        if p[-1] > 1+s//2 or rank_limit and r != rank_limit:
            continue
        flags = flag_count(r,p)
        for b in range(r//2+1):
            h = r-2*b
            for e in range(h//2+1):
                bits = cost(n,d,k,c,v,a,j,b,h,e) + (width-r)*other
                result += (flags << bits) // module_automorphisms(h,b,e)
    return result


@cache
def extensions(n,d,k,c,v,a,j):
    if c == 1:
        return abelian_seed(d,a,j,n-d)
    old_c = c-1
    old_v = v if c >= 3 else 0
    total = 0
    for w in range(1,k-old_v+1):
        if (old_c,old_v) not in tighter_profiles(n-w,d,k-w):
            continue
        old = extensions(n-w,d,k-w,old_c,old_v,a,j)
        if old:
            total += old * factor(n-w,d,k-w,old_c,old_v,a,j,w,v if c==2 else 0)
    if n==d+k and c==2:
        return min(total, class_two_count(d,a,j,k))
    return total


def run(start,stop):
    rows = {m: [] for m in range(start,stop+1)}
    for d in range(2, stop-2):
        for m, row in rows.items():
            n = m-3
            if d <= n:
                row.append(sum(extensions(n,d,k,c,v,a,j)
                           for a in range(1,d//2+1) for j in range((d-2*a)//2+1)
                           for k in range(n-d+1) for c,v in tighter_profiles(n,d,k)))
        for func in (extensions, factor, spectrum, cost):
            func.cache_clear()
    if any(23 <= m <= 28 for m in rows):
        normal_log = Path(__file__).with_name("exception_normal_verified.log")
        normal_rows = [
            line.split() for line in normal_log.read_text().splitlines()
            if " exact absolute residual bound " in line
        ]
        normal_bounds = {int(fields[0]): int(fields[-1]) for fields in normal_rows}
        assert len(normal_bounds) == len(normal_rows)
    for m, row in rows.items():
        rank = (2*m-1)//3
        num,den = higman_lower(rank,m-rank)
        total = sum(row)
        if 23 <= m <= 28:
            assert (den*total << 14) < num
            combined = normal_bounds[m] + total
            assert (den * combined << 15) < num
            margin = (num // (den * combined)).bit_length() - 1
            assert margin == (23, 29, 38, 31, 25, 15)[m - 23]
        print(m, (total-1).bit_length(), 'exact S3 upper bound', total, flush=True)


if __name__ == '__main__':
    run(*map(int,sys.argv[1:]))
