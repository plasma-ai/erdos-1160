"""Verify all new orders in the exact m=17 group-count comparison."""

from cohomology_12288 import higman_lower
from nonsolvable_131072 import nonsolvable_bound
from order_81920 import bound as bound_81920
from order_98304 import bound as bound_98304
from order_118098 import bound as bound_118098
from screen_131072 import solvable_bound


def main():
    numerator, denominator = higman_lower(11, 6)
    exceptions = {
        81920: bound_81920(),
        98304: bound_98304(),
        118098: bound_118098(),
    }
    values = {}
    generic_exceptions = set()
    for order in range(65537, 131072):
        generic = solvable_bound(order)
        if generic * denominator >= numerator:
            generic_exceptions.add(order)
        solvable = exceptions.get(order, generic)
        if order in exceptions:
            assert nonsolvable_bound(order) == 0
        upper = solvable + nonsolvable_bound(order)
        assert upper * denominator < numerator, order
        values[order] = upper

    assert len(values) == 65535
    assert generic_exceptions == set(exceptions)
    print('New order comparisons verified', len(values))
    largest = max(values, key=values.get)
    assert largest == 98304
    print('Largest upper bound at order', largest, values[largest])
    for order, value in sorted(exceptions.items()):
        print('Exceptional order upper bound', order, value)
    print('Order 131072 lower bound', (numerator + denominator - 1) // denominator)
    upper_half = sum(values.values())
    assert upper_half * denominator < numerator
    print('Cumulative upper-half bound', upper_half)
    print('Upper-half cumulative comparison verified')


if __name__ == '__main__':
    main()
