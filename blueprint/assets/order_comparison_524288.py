"""Verify the group-count comparison at every new order for m=19."""

from screen_524288 import solvable_bound
from cohomology_12288 import higman_lower
from nonsolvable_524288 import nonsolvable_bound
from odd_cofactor_524288 import bounds as odd_cofactor_bounds
from order_327680 import bound as bound_327680
from order_354294 import bound as bound_354294
from order_393216 import bound as bound_393216
from order_442368 import bound as bound_442368


def upper_bounds():
    numerator, denominator = higman_lower(12, 7)
    dedicated = odd_cofactor_bounds()
    dedicated.update({327680: bound_327680(), 393216: bound_393216(),
                      442368: bound_442368()})
    cumulative_refinement = {354294: bound_354294()}
    results = {}
    exceptions = set()
    for order in range(262145, 524288):
        generic = solvable_bound(order)
        if generic * denominator >= numerator:
            exceptions.add(order)
        solvable = dedicated.get(order, cumulative_refinement.get(order, generic))
        upper = solvable + nonsolvable_bound(order)
        assert upper * denominator < numerator, order
        results[order] = upper
    assert len(results) == 262143
    assert exceptions == set(dedicated)
    return results, dedicated


def main():
    values, dedicated = upper_bounds()
    numerator, denominator = higman_lower(12, 7)
    largest = max(values, key=values.get)
    print('New order comparisons verified', len(values))
    print('Largest upper bound at order', largest, values[largest])
    for order in sorted(dedicated):
        print('Dedicated solvable bound at order', order, dedicated[order])
    print('Order 524288 lower bound', (numerator + denominator - 1) // denominator)
    upper_half = sum(values.values())
    print('Upper-half sum bound', upper_half)
    print('Upper-half sum verified', upper_half * denominator < numerator)


if __name__ == '__main__':
    main()
