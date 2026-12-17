"""Count Frattini rank and order-three action profiles by equivariant extensions."""

from functools import cache
from math import log2

from cohomology_12288 import P_CLASS_TWO_1024, abelian_count, inversion_pairs, order_three_actions, profiles
from mixed_16384 import count_by_rank
from tensor_kernel_bounds import tensor_extension_exponent


@cache
def count_marked(n,d,moving,k,c,first):
    """Bound isomorphism classes of a group with a specified action of C3."""
    actions = order_three_actions(d)
    if k == 0:
        return abelian_count(n,d)*actions
    if n < 10:
        return count_by_rank(n,d)*actions
    if n == 10:
        total = count_by_rank(n,d)
        elementary = P_CLASS_TWO_1024[d-1]
        possible_elementary = c == 2 and first == k
        return (total if possible_elementary else total-elementary)*actions

    fixed = d-2*moving
    fixed_quadratics = fixed*(fixed+1)//2 + moving**2
    moving_quadratics = moving*(moving+1)//2 + fixed*moving
    result = 0
    for width in (1,2):
        previous_n, previous_k = n-width, k-width
        if previous_k < 0 or previous_n < d:
            continue
        slack = previous_n-d
        loss = max(0,(2*moving_quadratics if width == 1 else fixed_quadratics)-slack)
        for old_class,old_first in profiles(previous_n,d,previous_k):
            if not old_class <= c <= old_class+1:
                continue
            if not old_first <= first <= old_first+(width if c == 2 else 0):
                continue
            count = count_marked(previous_n,d,moving,previous_k,old_class,old_first)
            exponent = tensor_extension_exponent(previous_n,d,previous_k,old_class,old_first)
            result += count * 2**max(0,exponent-loss)
    return result


def total_marked(n,d,moving):
    return sum(count_marked(n,d,moving,k,c,first)
               for k in range(n-d+1) for c,first in profiles(n,d,k))


def s3_bound(n):
    bounds = {}
    for d in range(2,n+1):
        bounds[d] = sum(total_marked(n,d,moving)*inversion_pairs(n,d,moving)
                        for moving in range(1,d//2+1))
    return bounds


if __name__ == '__main__':
    result = s3_bound(12)
    for d,value in result.items():
        print(d,value,round(log2(value),4))
    print('total',sum(result.values()),log2(sum(result.values())))
