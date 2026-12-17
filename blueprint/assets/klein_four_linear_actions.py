"""Bound the ordered pairs of commuting involutions on a binary vector space."""

from fractions import Fraction
from functools import cache
from math import log2, prod

from cohomology_12288 import gaussian, gl


@cache
def image_spanning_pairs(quotient, image):
    return sum(
        gaussian(image, size) * (-1)**(image - size) * 2**((image - size) * (image - size - 1) // 2)
        * prod(2**(2 * size) - 2**i for i in range(quotient))
        for size in range(image + 1)
    )


@cache
def zero_product_count(dimension):
    return sum(
        gaussian(dimension, kernel) * gaussian(kernel, image)
        * image_spanning_pairs(dimension - kernel, image)
        for kernel in range(dimension + 1)
        for image in range(kernel + 1)
    )


@cache
def linear_action_bound(dimension):
    total = Fraction(0)
    for regular in range(dimension // 4 + 1):
        remainder = dimension - 4 * regular
        stabilizer = gl(regular) * gl(remainder) * 2**(3 * regular**2 + 2 * regular * remainder)
        total += Fraction(gl(dimension) * zero_product_count(remainder), stabilizer)
    return total.numerator // total.denominator


if __name__ == '__main__':
    for dimension in range(1, 33):
        print(dimension, log2(linear_action_bound(dimension)))
