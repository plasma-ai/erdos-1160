"""Check the solvable group bounds for odd cofactors 9 and 15 at m=19."""

from math import log2

from screen_524288 import kernels
from cohomology_12288 import higman_lower
from nonsolvable_524288 import nonsolvable_bound
import odd_cofactor_262144 as prior


def bounds():
    prior.kernels = kernels
    return prior.bounds(15)


def main():
    numerator, denominator = higman_lower(12, 7)
    for order, solvable in sorted(bounds().items()):
        nonsolvable = nonsolvable_bound(order)
        total = solvable + nonsolvable
        assert total * denominator < numerator
        print(order, 'solvable', solvable)
        print(order, 'nonsolvable', nonsolvable)
        print(order, 'total', total, 'log2', log2(total))


if __name__ == '__main__':
    main()
