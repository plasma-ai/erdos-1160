"""Check the solvable groups with odd parts at least 129."""

from fractions import Fraction
from pathlib import Path

from middle_solvable_rank_split import compare
from middle_solvable_shells import higman, kernel_bounds


def map_depth_bounds():
    bounds = kernel_bounds()
    path = Path(__file__).with_name('unweighted_map_depth_finite_kernels.tsv')
    refined = {}
    for line in path.read_text().splitlines():
        n, upper, *_ = map(int, line.split())
        refined[n] = Fraction(upper, 4)
    assert set(refined) == set(range(19, 141))
    for n, upper in refined.items():
        bounds[n] = min(bounds[n], upper)
    return bounds


def main():
    bounds = map_depth_bounds()
    remaining = compare(bounds)
    assert all(remaining[m] < 8 for m in range(57, 102))
    print('Solvable odd parts at least 129 are below g(2^m)/4 from m=57 through 101.')


if __name__ == '__main__':
    main()
