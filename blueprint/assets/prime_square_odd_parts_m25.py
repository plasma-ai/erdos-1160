"""Count the solvable groups with odd parts 25 and 49 at m=25."""

from math import log2

from cofactors_15_45 import group_bound
from odd_cofactor_262144 import generated
from screen_16777216 import kernels


def extension_field_product(p, left, right):
    """Multiply in F_p[i] with i squared equal to -1, for p congruent to 3 mod 4."""
    a, b = left % p, left // p
    c, d = right % p, right // p
    return (a * c - b * d) % p + p * ((a * d + b * c) % p)


def power(p, value, exponent):
    result = 1
    for _ in range(exponent):
        result = extension_field_product(p, result, value)
    return result


def actions(p):
    size = p * p
    exponent = (p - 1) & -(p - 1)
    frobenius = tuple(2 * x % size for x in range(size))
    cyclic = tuple(tuple(u * x % size for x in range(size))
                   for u in range(1, size) if pow(u, exponent, size) == 1)
    if len(cyclic) != exponent:
        raise AssertionError('The cyclic automorphism group is missing Sylow elements')
    yield cyclic, frobenius, ((p, 1),)

    frobenius = tuple((2 * (x % p)) % p + p * ((2 * (x // p)) % p)
                      for x in range(size))
    if p == 5:
        diagonal = tuple((2 * (x % p)) % p + p * (x // p) for x in range(size))
        swap = tuple(x // p + p * (x % p) for x in range(size))
        elementary = generated((diagonal, swap))
    elif p == 7:
        value = next(a for a in range(1, size)
                     if power(p, a, 16) == 1 and power(p, a, 8) != 1)
        multiply = tuple(extension_field_product(p, value, x) for x in range(size))
        conjugate = tuple(x % p + p * (-(x // p) % p) for x in range(size))
        elementary = generated((multiply, conjugate))
    else:
        raise ValueError('Only the cofactors 25 and 49 are supported')
    if len(elementary) != 32:
        raise AssertionError('The elementary automorphism group has the wrong Sylow order')
    yield tuple(sorted(elementary)), frobenius, ((p, 2),)


def bounds(kernel_bound=kernels):
    return {
        p * p * 2**exponent: sum(
            group_bound(exponent, sylow, frobenius, ranks, kernel_bound)
            for sylow, frobenius, ranks in actions(p)
        )
        for p, exponent in ((5, 20), (7, 19))
    }


def main():
    result = bounds()
    total = sum(result.values())
    if total >= 2**639 or result[49 << 19] >= 2**543:
        raise AssertionError('The prime-square odd parts exceeded the stated bounds')
    for order, value in result.items():
        print(order, value, log2(value))
    print('Total', total, log2(total))


if __name__ == '__main__':
    main()
