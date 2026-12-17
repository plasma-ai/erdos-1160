"""Compare the cumulative nonsolvable groups of odd part 21 with Higman."""

from fractions import Fraction as F
from pathlib import Path


FIRST_COMPARISON = 86
LAST_COMPARISON = 331
QUOTIENTS = ((8, F(8, 3)), (9, F(37, 10)))


def higman(m):
    return F(2 * m**3, 27) - F(4 * m**2, 9) + F(2 * m, 9) - 2


def kernel_bounds():
    path = Path(__file__).with_name('unweighted_finite_kernels.tsv')
    values = {}
    for row in path.read_text().splitlines():
        fields = row.split()
        if len(fields) == 7:
            exponent, quarter_bits = map(int, fields[:2])
            values[exponent] = F(quarter_bits, 4)
    if not set(range(19, LAST_COMPARISON - 7)) <= values.keys():
        raise AssertionError('The finite kernel table does not cover the comparison range')
    return values


def kernel_exponent(n, kernels):
    elementary = F(n**3, 8) + n.bit_length()
    return min(kernels.get(n, elementary), elementary)


def finite_comparison(kernels, last_comparison, last_kernel):
    minimum_gap = None
    for m in range(FIRST_COMPARISON, last_comparison + 1):
        terms = [F(0), F(0)]
        for b, linear in QUOTIENTS:
            for n in range(1, min(last_kernel, m - b) + 1):
                terms.append(kernel_exponent(n, kernels) + F(n**2, 2) + linear * n + 3)
        gap = higman(m) - max(terms) - len(terms).bit_length()
        if gap <= 8:
            raise AssertionError(f'The odd-part 21 bound exceeds its budget at m={m}')
        if minimum_gap is None or gap < minimum_gap[0]:
            minimum_gap = (gap, m)
    return minimum_gap


def main():
    assert 21**6 < 64**5 and 3**5 < 2**8 and 7 < 2**3
    kernels = kernel_bounds()
    finite_gap, finite_m = finite_comparison(
        kernels, LAST_COMPARISON, LAST_COMPARISON - 8
    )
    assert (finite_gap, finite_m) == (F(144997, 27), 86)
    print(f'Finite m={FIRST_COMPARISON}..{LAST_COMPARISON}: gap {finite_gap} at m={finite_m}')
    print('The cumulative odd-part 21 count is below g(2^m)/256.')


if __name__ == '__main__':
    main()
