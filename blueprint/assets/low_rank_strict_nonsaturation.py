"""Check a uniform strictly nonsaturated comparison at low Frattini rank."""

from fractions import Fraction as F
from math import comb

N = 265
H = 19
LOG_N = F(81, 10)
DATA = (2+F(2, N))*LOG_N/N+F(4, N)
LOW = F(1, 2)
HIGH = F(5, 8)
TARGET = F(2, 9)-F(13, 9*N)-F(49, 3*N*N)


def cubic_deficit(x):
    return F(2, 27)-x*x*(1-x)/2


def map_parameters(h, width):
    gap = comb(h, 2)-width
    if gap <= 3:
        loss = (4, 2, 1)[gap-1]
        return h-2, h-loss
    a = next(a for a in range(1, h-1)
             if (a+1)*(2*h-a-2)//2 >= width+4)
    return a, h-1


def linear_quadratic_max(first, second):
    values = [0, first/N+F(second, N*N)]
    if first > 0 and second < 0 and first*N < -2*second:
        values.append(-first*first/(4*second))
    return max(values)


def ordinary_passes(left, right, h, width):
    a, dimension = map_parameters(h, width)
    quadratic = ((h+1)*(1-left)**2-(1-right)*right-dimension*left*left)/2
    linear = F(dimension, 2)*right-F(h*(h-1), 2)*(1-right)+2*dimension*a*right
    constant = (-F(h+3, 2)*width*width+F(h*(h-1), 2)*width+dimension*width
                -dimension*a*(2*a+1)+5*dimension+2)
    expense = quadratic+linear_quadratic_max(linear, constant)
    expense += DATA+F(1, 2)+left-left*left
    return N*cubic_deficit(right)+TARGET > expense


def breadth_passes(left, right, h, width):
    s = h+1
    coefficient = F(s*s+s, N)*(1-left)-(left-F(s, N))*(left-F(s+1, N))/2
    if coefficient > 0:
        return False
    deepest = 1-left
    shallowest = max(0, 1-right-F(width, N))
    deepest_cost = deepest**2/2+coefficient*N*deepest/s
    shallowest_cost = shallowest**2/2+coefficient*N*shallowest/s
    expense = DATA+F(3, 2)*right-right*right
    defect_cost = max(0, deepest_cost)-left**2/2+right/N
    deficit = cubic_deficit(right)
    if N*deficit+TARGET <= expense+defect_cost:
        return False
    first_breadth = s*s*(1-right)
    bonus = first_breadth/N if shallowest and N*N*deficit >= first_breadth else 0
    return N*deficit+TARGET+bonus > expense+max(shallowest_cost, deepest_cost)


def large_h_passes(left, right):
    deficit = N*cubic_deficit(right)+H*(left-F(1, 2))
    map_error = 4*right-2*right*right+F(16, N)
    lift_error = F(9, 16)*(1-left)**2
    weight_and_power = F(1, 2)+left-left*left
    return deficit+TARGET > map_error+lift_error+weight_and_power+DATA


def check():
    if N ** LOG_N.denominator >= 2 ** LOG_N.numerator:
        raise ArithmeticError('The metadata logarithm exceeds its bound.')
    expense = F(3, 2) + F(16, N) + F(9, 16) + F(1, 2) + DATA + F(3, 8)
    if F(5 * N, 432) + TARGET <= expense:
        raise ArithmeticError('The rank range below n/2 exceeds the target.')
    high_rank_coverage = F(172, 100)
    if not all(
        high_rank_coverage / 2 ** gap < bound
        for gap, bound in enumerate((F(29, 32), F(5, 8), F(1, 4)), 1)
    ):
        raise ArithmeticError('The near-gap high-rank coverage exceeds its bound.')

    pending = [(LOW, HIGH, 0)]
    cells = 0
    map_checks = 0
    while pending:
        left, right, depth = pending.pop()
        passed = large_h_passes(left, right)
        for h in range(4, H):
            if not passed:
                break
            for width in range(h, comb(h, 2)):
                map_checks += 1
                if not ordinary_passes(left, right, h, width) and not breadth_passes(left, right, h, width):
                    passed = False
                    break
        if passed:
            cells += 1
            continue
        if not (depth < 14):
            raise ArithmeticError(f'Failed interval check: {(left, right, h, width)}')
        middle = (left+right)/2
        pending.extend(((left, middle, depth+1), (middle, right, depth+1)))
    print(f'Checked {cells} intervals and {map_checks} map tests for all n >= {N}.')


if __name__ == '__main__':
    check()
