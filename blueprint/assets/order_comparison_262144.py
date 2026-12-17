"""Check the m=18 comparison at every new order."""

from screen_262144 import solvable_bound
from cohomology_12288 import higman_lower
from nonsolvable_262144 import nonsolvable_bound
from odd_cofactor_262144 import bounds as odd_cofactor_bounds
from order_163840 import bound as bound_163840
from order_196608 import bound as bound_196608


def upper_bounds():
    numerator, denominator = higman_lower(11, 7)
    dedicated = odd_cofactor_bounds()
    dedicated.update({163840: bound_163840(), 196608: bound_196608()})
    results = {}
    exceptions = set()
    for order in range(131073, 262144):
        generic = solvable_bound(order)
        if generic * denominator >= numerator:
            exceptions.add(order)
        upper = dedicated.get(order, generic) + nonsolvable_bound(order)
        assert upper * denominator < numerator, order
        results[order] = upper
    assert len(results) == 131071
    assert exceptions == set(dedicated)
    return results, dedicated


def main():
    values, dedicated = upper_bounds()
    numerator, denominator = higman_lower(11, 7)
    largest = max(values, key=values.get)
    assert largest == 221184
    print('New order comparisons verified', len(values))
    print('Largest upper bound at order', largest, values[largest])
    for order in sorted(dedicated):
        print('Dedicated solvable bound at order', order, dedicated[order])
    print('Order 262144 lower bound', (numerator + denominator - 1) // denominator)
    upper_half = sum(values.values())
    assert upper_half * denominator < numerator
    print('Upper-half sum bound', upper_half)


if __name__ == '__main__':
    main()
