"""Count solvable groups with odd parts 15 and 45 at m=21."""

from math import log2, prod

from cohomology_12288 import gl, higman_lower, prime_part
import odd_cofactor_262144 as earlier
from screen_1048576 import kernels


def actions_45():
    cyclic = [tuple(unit * x % 45 for x in range(45))
              for unit in range(45) if pow(unit, 4, 45) == 1]
    assert len(cyclic) == 8
    yield cyclic, tuple(2 * x % 45 for x in range(45)), ((3, 1), (5, 1))

    def product_action(first, second):
        return tuple(first[x % 9] + 9 * second[x // 9] for x in range(45))

    elementary, frobenius_9 = next((group, frobenius)
                                    for _, group, frobenius, _ in earlier.actions()
                                    if len(group) == 16)
    scalar_actions = [tuple(unit * y % 5 for y in range(5)) for unit in range(1, 5)]
    elementary = [product_action(first, second)
                  for first in elementary for second in scalar_actions]
    frobenius = product_action(frobenius_9, scalar_actions[1])
    assert len(elementary) == 64
    yield elementary, frobenius, ((3, 2), (5, 1))


def presentation(quotient):
    if len(quotient) == 1:
        return (), 0
    if 2 * max(map(earlier.element_order, quotient)) >= len(quotient):
        return earlier.cyclic_index_two_presentation(quotient)

    frattini_generators = sorted({earlier.power(element, 2) for element in quotient})
    generators = []
    span = earlier.generated(frattini_generators)
    for element in sorted(quotient, key=lambda x: (earlier.element_order(x), x)):
        if element not in span:
            generators.append(element)
            span = earlier.generated(frattini_generators + generators)
    rank = len(generators)
    exponent = len(quotient).bit_length() - 1
    relation_count = rank * (rank + 1) // 2 + rank * (exponent - rank)
    return tuple(generators), relation_count


def group_bound(exponent, sylow, frobenius, ranks, kernel_bound):
    types, _ = earlier.characters(frobenius)
    degrees = tuple(map(len, types))
    total = sum(kernel_bound(exponent, rank) * len(sylow)**rank for rank in range(1, exponent + 1))
    for quotient in earlier.subgroups(sylow):
        n = exponent - (len(quotient).bit_length() - 1)
        generators, relation_count = presentation(quotient)
        for rank in range(2, n + 1):
            extension = 0
            for profile in earlier.profiles(degrees, rank):
                fixed = profile[0]
                if fixed == rank:
                    continue
                linear = prod(earlier.linear_choices(frobenius, gen, profile)
                              for gen in generators)
                lift_exponent = len(generators) * sum(profile) * (n - rank)
                lift_exponent += relation_count * (fixed + n - rank)
                extension = max(extension, linear * 2**lift_exponent)
            action_count = prod(prime_part(gl(rank), p)**d for p, d in ranks)
            total += kernel_bound(n, rank) * action_count * extension
    return total


def small_cofactor_bound(cofactor, exponent, kernel_bound):
    return sum(group_bound(exponent, sylow, frobenius, ranks, kernel_bound)
               for odd, sylow, frobenius, ranks in earlier.actions() if odd == cofactor)


def bounds(kernel_bound=kernels):
    return {
        15 * 2**17: small_cofactor_bound(15, 17, kernel_bound),
        45 * 2**15: sum(group_bound(15, *profile, kernel_bound) for profile in actions_45()),
    }


if __name__ == '__main__':
    numerator, denominator = higman_lower(13, 8)
    for order, bound in sorted(bounds().items()):
        assert bound * denominator < numerator
        print('Order', order, 'solvable upper bound', bound, 'log2', log2(bound))
