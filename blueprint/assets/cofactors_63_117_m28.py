"""Apply the earlier Fitting refinements at odd parts 63 and 117."""

from math import log2

from cofactor_117_m23 import solvable_117
from cohomology_12288 import higman_lower
from cofactors_27_63_m22 import solvable_63
from other_32768 import nontrivial, solvable_bound
from solvable_composite_m28 import use_m28_bounds


def bounds():
    with use_m28_bounds():
        return {
            63 << 22: solvable_63(solvable_bound, nontrivial, sylow_exponent=22),
            117 << 21: solvable_117(solvable_bound, nontrivial, sylow_exponent=21),
        }


def main():
    counts = bounds()
    total = sum(counts.values())
    numerator, denominator = higman_lower(18, 10)
    if any(count <= 0 for count in counts.values()) or 128 * total * denominator >= numerator:
        raise AssertionError('The odd-part 63 and 117 subtotal exceeds H/128')
    for order, count in counts.items():
        print('Order', order, 'solvable upper exponent', log2(count))
    print('Combined solvable upper exponent', log2(total))


if __name__ == '__main__':
    main()
