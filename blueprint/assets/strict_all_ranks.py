"""Exact unweighted comparison for strictly nonsaturated kernels."""

from fractions import Fraction as F
from functools import cache
from math import comb

import low_rank_strict_nonsaturation as low

N = 330
H = low.H
LOG_N = F(17, 2)
DATA = (2+F(2, N))*LOG_N/N+F(4, N)
TARGET = -F(2, 9)-F(13, 9*N)-F(58, 27*N*N)


def cubic_deficit(left, right):
    return low.cubic_deficit(max(left, min(F(2, 3), right)))


@cache
def map_strata(h, width):
    a, dimension = low.map_parameters(h, width)
    full = comb(h, 2)
    if full-width >= 4:
        return ((a, dimension, 0, 0),)
    strata = [(a, dimension+1, 0, 1)]
    for rank_two in range(dimension+1):
        coverage = (
            (2**rank_two-1)*F(3, 2**h)
            +(2**dimension-2**rank_two)*F(3, 2**(2*h-3))
            +(2**width-2**dimension)*F(429, 250*2**full)
        )
        if coverage >= 1:
            strata.append((a, dimension, rank_two, 1))
            break
    return tuple(strata)


@cache
def flag_gain(h, width):
    s = h+1
    slack = comb(s, 2)-width
    return sum(max(0, k-2, comb(k-1, 2)-slack) for k in range(1, s+1))-comb(h, 2)


def ordinary_passes(left, right, h, width):
    flag = flag_gain(h, width)
    base = N*cubic_deficit(left, right)+TARGET-DATA-(1-left*left)/2
    for a, dimension, rank_two, union in map_strata(h, width):
        quadratic = ((h+1)*(1-left)**2-(1-right)*right-dimension*left*left)/2
        linear = (F(dimension, 2)*right-(comb(h, 2)+flag)*(1-right)
                  +2*((dimension-rank_two)*a+rank_two)*right)
        constant = (-F(h+3, 2)*width*width+(comb(h, 2)+flag)*width+dimension*width
                    -(dimension-rank_two)*a*(2*a+1)-3*rank_two+5*dimension+2+union)
        if base <= quadratic+low.linear_quadratic_max(linear, constant):
            return False
    return True


def first_breadth_passes(left, right, s, width, deficit, expense):
    y = 1-left
    coefficient = F(s, N)*y-(left-F(s, N))*(left-F(s+1, N))/2
    if coefficient > 0:
        return False
    quadratic = (F(s+3, 2)*y*y+F(width, 2*s)*right*right
                 +F(2*s+1, 2*s)*left*y)
    loss = min(left*left*y, right*right*(1-right))/(2*s)
    inverse = (2*width*(1-right)+F(2*s+1, 2*s)*right*width
               +F(s+1, 2)*(1-right))
    inverse_square = F((s+1)*width*(width-1), 2)
    bonus = 0
    if N**3*(deficit+loss) >= N*inverse+2*inverse_square:
        bonus = inverse/N+inverse_square/N**2
    return N*(deficit+loss)+TARGET+bonus > expense+quadratic


def breadth_passes(left, right, h, width):
    s = h+1
    coefficient = F(s*s+s, N)*(1-left)-(left-F(s, N))*(left-F(s+1, N))/2
    if coefficient > 0:
        return False
    deepest = 1-left
    slope = coefficient*N/s
    penalty = left*left/2-right/N
    rank = left
    expense = DATA+rank*(1-rank)/2
    deficit = cubic_deficit(left, right)
    base = N*deficit+TARGET-expense
    if base <= max(0, deepest*deepest/2+slope*deepest)-3*penalty:
        return False
    for defect in range(3):
        if defect == 0 and first_breadth_passes(left, right, s, width, deficit, expense):
            continue
        shallowest = max(0, 1-right-F(width+defect+comb(defect, 2), N))
        first_breadth = s*s*max(0, 1-right-F(defect, N))
        for depth in (shallowest, deepest):
            bonus = 0
            if (shallowest and N*N*(deficit+depth*left*left/(2*s))
                    >= (s+1)*depth/2+first_breadth):
                bonus = first_breadth/N
            if base+bonus <= depth*depth/2+slope*depth-defect*penalty:
                return False
    return True


def large_h_passes(left, right):
    deficit = N*cubic_deficit(left, right)+H*(left-F(1, 2))
    map_error = 4*right-2*right*right+F(16, N)
    lift_error = F(9, 16)*(1-left)**2
    power = (1-left*left)/2
    return deficit+TARGET > map_error+lift_error+power+DATA


def check():
    if not (F(429, 250) >= F(1716, 1000) > F(1533, 1000)):
        raise ArithmeticError('F(429, 250) >= F(1716, 1000) > F(1533, 1000)')
    if not (map_strata(9, 35) == ((7, 6, 0, 1), (7, 5, 5, 1))):
        raise ArithmeticError('map_strata(9, 35) == ((7, 6, 0, 1), (7, 5, 5, 1))')
    if not (flag_gain(9, 35) == 34):
        raise ArithmeticError('flag_gain(9, 35) == 34')
    pending = [(F(1, 2), F(1), 0)]
    cells = 0
    profiles = 0
    while pending:
        left, right, depth = pending.pop()
        passed = large_h_passes(left, right)
        for h in range(4, H):
            if not passed:
                break
            for width in range(h, comb(h, 2)):
                profiles += 1
                if not ordinary_passes(left, right, h, width) and not breadth_passes(left, right, h, width):
                    passed = False
                    break
        if passed:
            cells += 1
            continue
        if depth >= 18:
            raise ArithmeticError((left, right, h, width, large_h_passes(left, right)))
        middle = (left+right)/2
        pending.extend(((left, middle, depth+1), (middle, right, depth+1)))
    print(f'Checked {cells} high-rank intervals and {profiles} profiles for all n >= {N}.')


if __name__ == '__main__':
    if N ** LOG_N.denominator >= 2 ** LOG_N.numerator:
        raise ArithmeticError('The metadata logarithm exceeds its bound.')
    if F(5*N, 432)+TARGET <= F(3, 2)+F(16, N)+F(9, 16)+F(1, 2)+DATA:
        raise ArithmeticError('The lower rank interval failed.')
    check()
