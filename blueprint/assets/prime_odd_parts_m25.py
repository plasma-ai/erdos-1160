"""Cumulative count at m=25 for prime odd parts at least five."""

from fractions import Fraction
from math import log2

from cohomology_12288 import gl, higman_lower, prime_part
from cofactors_5_9_27 import bound_5
from odd_cofactor_262144 import unipotent_count
from screen_16777216 import kernels


def neither_normal_seven(sylow_exponent, kernel_bound=kernels):
    kernel_exponent = sylow_exponent - 1
    subtotal = 0
    for rank in range(6, kernel_exponent + 1):
        odd_actions = prime_part(gl(rank), 7)
        width = kernel_exponent - rank
        for multiplicity in range(1, rank // 6 + 1):
            fixed = rank - 6 * multiplicity
            fixed_actions = unipotent_count(fixed, 1, 2)
            moving_actions = gl(multiplicity, 8)
            lift = (fixed + 2 * multiplicity + 1) * width + fixed
            subtotal += (
                kernel_bound(kernel_exponent, rank) * odd_actions * fixed_actions * moving_actions << lift
            )
    return subtotal


def subtotals(exponent=25, kernel_bound=kernels, *, small_quotient_counts=False):
    quotient_counts = {5: 3, 6: 6} if small_quotient_counts else {}
    normal = 0
    larger_quotients = 0
    for quotient_bits in range(3, exponent + 1):
        choices = quotient_counts.get(quotient_bits, 2**quotient_bits)
        for kernel_exponent in range(exponent - quotient_bits + 1):
            ranks = range(1, kernel_exponent + 1) if kernel_exponent else (0,)
            for rank in ranks:
                count = kernel_bound(kernel_exponent, rank) if kernel_exponent else 1
                normal += count << (quotient_bits * rank + 1 + quotient_bits)
                if quotient_bits >= 5:
                    weight = kernel_exponent * rank + kernel_exponent + 2 * rank
                    larger_quotients += count * choices << weight

    five = 1 + sum(bound_5(kernel_bound, sylow_exponent=a) for a in range(1, exponent - 2))
    seven = sum(neither_normal_seven(a, kernel_bound) for a in range(1, exponent - 2))
    return normal, larger_quotients, five, seven


def main():
    exponent = 25
    normal, larger_quotients, five, seven = subtotals()
    lower = max(Fraction(*higman_lower(rank, exponent - rank)) for rank in range(1, exponent))
    total = normal + larger_quotients + five + seven
    if not 32 * total < lower:
        raise AssertionError('Prime odd part subtotal exceeded one thirty-second of the Higman bound')
    for name, count in (
        ('Normal Sylow over all primes', normal),
        ('Nonnormal quotients with b >= 5', larger_quotients),
        ('Odd part five', five),
        ('Neither normal with odd part seven', seven),
        ('Combined bound', total),
    ):
        print(name, round(log2(count), 9))
    print('Higman lower bound log2', round(log2(lower.numerator) - log2(lower.denominator), 9))


if __name__ == '__main__':
    main()
