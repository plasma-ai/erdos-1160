"""Verify every mixed order for the exact m=14 case."""

from contextlib import redirect_stdout
from io import StringIO

from cohomology_12288 import bounds_12288, higman_lower
from mixed_16384 import ROWS, mixed_bounds
from odd_parts_16384 import bounds as odd_bounds

with redirect_stdout(StringIO()):
    from order_comparison_8192 import bounds as earlier_bounds


def main():
    numerator, denominator = higman_lower(9, 5)
    assert numerator > 2**122 * denominator
    unknown_mixed = set()
    tabulated_max = 0
    for n in range(1, 16384):
        if n.bit_count() == 1:
            continue
        parts = ROWS[n-1][:2]
        if min(parts) < 0:
            unknown_mixed.add(n)
        else:
            tabulated_max = max(tabulated_max, sum(parts))
    bounds = mixed_bounds()
    assert not set(bounds).intersection(odd_bounds)
    bounds.update(odd_bounds)
    assert 12288 not in bounds
    bounds[12288] = sum(bounds_12288())
    assert len(bounds) == 17
    assert not set(bounds).intersection(earlier_bounds)
    bounds.update(earlier_bounds)
    assert unknown_mixed == set(bounds)
    assert len(bounds) == 25
    assert max(tabulated_max, max(bounds.values())) < 2**122
    print('Exact mixed-order upper bounds supplying missing table entries', len(bounds))
    print('Largest tabulated mixed count', tabulated_max)
    print('Largest upper bound', max(bounds.values()))
    print('Order 16384 lower bound', (numerator + denominator - 1)//denominator)


if __name__ == '__main__':
    main()
