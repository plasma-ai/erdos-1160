"""Compare finite nonsolvable logarithmic odd-part shells with Higman."""

from fractions import Fraction as F
from functools import cache
from pathlib import Path

MIN_COMPARISON = 102
MAX_COMPARISON = 330
RHO = F(84, 53)


def higman(m):
    return F(2 * m**3, 27) - F(4 * m**2, 9) + F(2 * m, 9) - 2


@cache
def log_upper(x):
    return F((x**64).bit_length(), 64)


def kernel_bounds():
    path = Path(__file__).with_name('unweighted_finite_kernels.tsv')
    values = {}
    for row in path.read_text().splitlines():
        fields = row.split()
        if len(fields) == 7:
            exponent, quarter_bits = map(int, fields[:2])
            values[exponent] = F(quarter_bits, 4)
    if not set(range(19, MAX_COMPARISON + 1)) <= values.keys():
        raise AssertionError('The finite kernel table does not cover the comparison range')
    return values


def upper_exponent(a, b, kernel):
    size = a + b
    absolute = F(a**3, 8) + F(b**3, 8) / RHO**2
    absolute += (F(5, 6) + log_upper(size) / 20) * size**2 + F(17 * size, 2)
    if b > 104:
        return absolute

    # The exponent of the Sylow 2-subgroup of the quotient lies
    # between 2 and floor(8b/5 - 3/2) for nonsolvable groups.
    limit = min(a, (16 * b - 15) // 10)
    marked = F(0)
    for j in range(2, limit + 1):
        size = j + b
        quotient = F(j**3, 8) + F(b**3, 8) / RHO**2
        quotient += (F(5, 6) + log_upper(size) / 20) * size**2 + F(17 * size, 2)
        extension = j * a + (a - j)**2 + (a - j) * b + a * log_upper(a + 1)
        term = kernel + quotient + extension
        marked = max(marked, term)
    marked += (limit - 1).bit_length()
    return min(absolute, marked)


def verify_cofactor_fifteen_budget():
    if higman(132) - F(1273805, 8) <= 7:
        raise AssertionError('The small cofactor-fifteen kernels exceed their budget')
    if F(4, 2**107) >= F(1, 128):
        raise AssertionError('The low-rank cofactor-fifteen kernels exceed their budget')
    if F(103, 101)**2 >= F(9, 8) or F(8 * 101, 2**25) >= F(1, 128):
        raise AssertionError('The high-rank cofactor-fifteen kernels exceed their budget')


def kernel_exponent(n, kernels):
    elementary = F(n**3, 8) + n.bit_length()
    return min(kernels.get(n, elementary), elementary)


def finite_cofactor_fifteen(kernels):
    worst = F(0)
    for m in range(6, MAX_COMPARISON + 1):
        n = m - 6
        exponent = kernel_exponent(n, kernels) + F(n**2, 2) + F(13 * n, 4) + 4
        worst = max(worst, exponent)
        if m >= 57 and higman(m) - worst - m.bit_length() <= 7:
            raise AssertionError(f'The finite cofactor-fifteen estimate fails at m={m}')


def main():
    if 3**53 <= 2**84:
        raise AssertionError('The rational lower bound on log2(3) fails')
    kernels = kernel_bounds()
    finite_cofactor_fifteen(kernels)
    worst = {}
    for a in range(2, MAX_COMPARISON - 5):
        kernel = kernel_exponent(a, kernels)
        for b in range(6, MAX_COMPARISON - a + 1):
            size = a + b
            upper = upper_exponent(a, b, kernel)
            worst[size] = max(worst.get(size, F(0)), upper + b - 2)

    failures = []
    cumulative = F(0)
    required_gap = None
    for m in range(8, MAX_COMPARISON + 1):
        cumulative = max(cumulative, worst.get(m, F(0)))
        gap = higman(m) - cumulative - 2 * m.bit_length()
        if gap <= 7:
            failures.append(m)
        if m >= MIN_COMPARISON:
            required_gap = gap if required_gap is None else min(required_gap, gap)
    if any(m >= MIN_COMPARISON for m in failures):
        raise AssertionError(f'Comparison failures in the required range: {failures}')
    verify_cofactor_fifteen_budget()
    print('Least exponent gap after shell multiplicities', required_gap)
    print('Last failed comparison exponent', max(failures, default=None))
    print('Exact nonsolvable shell comparisons passed')


if __name__ == '__main__':
    main()
