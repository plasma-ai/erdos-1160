"""Verify each new group order at m=20."""

from screen_1048576 import prior_screen
from cohomology_12288 import higman_lower
from cofactors_5_9_15_27 import bounds as small_cofactor_bounds
from cofactors_63_81 import bound_63, bound_81
from nonsolvable_1048576 import nonsolvable_bound
from order_786432 import bound as bound_786432


def upper_bounds():
    numerator, denominator = higman_lower(13, 7)
    dedicated = small_cofactor_bounds()
    dedicated.update({663552: bound_81(), 786432: bound_786432(), 1032192: bound_63()})
    results = {}
    exceptions = set()
    for order in range(524289, 1048576):
        generic = prior_screen.solvable_bound(order)
        if generic * denominator >= numerator:
            exceptions.add(order)
        nonsolvable = nonsolvable_bound(order)
        upper = dedicated.get(order, generic) + nonsolvable
        assert upper * denominator < numerator, order
        results[order] = upper
    assert len(results) == 524287
    assert exceptions == set(dedicated)
    return results, dedicated


def main():
    values, dedicated = upper_bounds()
    numerator, denominator = higman_lower(13, 7)
    largest = max(values, key=values.get)
    print('New order comparisons verified', len(values))
    print('Largest upper bound at order', largest, values[largest])
    for order in sorted(dedicated):
        print('Dedicated solvable bound at order', order, dedicated[order])
    print('Order 1048576 lower bound', (numerator + denominator - 1) // denominator)
    upper_half = sum(values.values())
    print('Upper-half sum bound', upper_half)
    print('Upper-half sum verified', upper_half * denominator < numerator)


if __name__ == '__main__':
    main()
