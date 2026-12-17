"""Count the odd part 27 using the exact Sylow 2-subgroup profiles."""

from collections import Counter
from functools import cache
from itertools import product
from math import log2, prod

import other_32768 as fitting
from cohomology_12288 import gl
from odd_cofactor_262144 import unipotent_count


IDENTITY = (0, 0, 0)
AMBIENT = tuple(product(range(8), range(2), range(2)))
ODD_FACTORS = ((3, 3),)


def multiply(left, right):
    a, b, c = left
    d, e, f = right
    return ((a + 3**b * d) % 8, b ^ e, c ^ f)


def generated(generators):
    seen = {IDENTITY}
    queue = [IDENTITY]
    for current in queue:
        for generator in generators:
            image = multiply(current, generator)
            if image not in seen:
                seen.add(image)
                queue.append(image)
    return frozenset(seen)


@cache
def element_order(element):
    current = element
    for order in range(1, 9):
        if current == IDENTITY:
            return order
        current = multiply(current, element)
    raise AssertionError('The group should have exponent eight')


def subgroups():
    trivial = frozenset((IDENTITY,))
    seen = {trivial: ()}
    queue = [trivial]
    for subgroup in queue:
        for element in AMBIENT:
            if element in subgroup:
                continue
            generators = seen[subgroup] + (element,)
            extension = generated(generators)
            if extension not in seen:
                queue.append(extension)
                seen[extension] = generators
    return queue


def presentation_profile(subgroup):
    exponent = len(subgroup).bit_length() - 1
    first = max(sorted(subgroup), key=element_order)
    cyclic = generated((first,))
    if cyclic == subgroup:
        return exponent, (element_order(first),), 1
    if len(cyclic) * 2 == len(subgroup):
        second = min(sorted(subgroup - cyclic), key=element_order)
        return exponent, (element_order(first), element_order(second)), 3
    if len(subgroup) == len(AMBIENT):
        return exponent, (2, 2, 4), 6

    squares = tuple({multiply(element, element) for element in subgroup})
    frattini = generated(squares)
    generators = []
    for element in sorted(subgroup, key=lambda x: (element_order(x), x)):
        if element not in frattini:
            generators.append(element)
            frattini = generated((*squares, *generators))
    if frattini != subgroup:
        raise AssertionError('The selected tuple must generate modulo Frattini')
    rank = len(generators)
    relations = rank * (rank + 1) // 2 + rank * (exponent - rank)
    return exponent, tuple(map(element_order, generators)), relations


@cache
def profiles():
    groups = subgroups()
    if len(groups) != 54:
        raise AssertionError('The Sylow subgroup census must contain 54 subgroups')
    return Counter(presentation_profile(group) for group in groups if len(group) > 1)


@cache
def extension_weight(kernel_exponent, rank, generator_orders, relations):
    estimates = []
    for moving in range(2, rank + 1):
        fixed = rank - moving
        moving_choices = moving**2 // 2
        lift_choices = (fixed + moving // 2) * (kernel_exponent - rank)
        relation_choices = relations * (kernel_exponent - moving)
        fixed_choices = prod(unipotent_count(fixed, 1, order) for order in generator_orders)
        exponent = len(generator_orders) * (moving_choices + lift_choices) + relation_choices
        estimates.append(fixed_choices * 2**exponent)
    return max(estimates)


@cache
def order_six_matrices(dimension):
    group_size = gl(dimension)
    return sum(
        group_size // (gl(dimension - 2 * moving) * gl(moving, 4))
        * unipotent_count(dimension - 2 * moving, 1, 2)
        * unipotent_count(moving, 2, 2)
        for moving in range(dimension // 2 + 1)
    )


def proper_nontrivial(kernel_exponent, kernel_bound, other_order, relations):
    total = 0
    for rank in range(8, kernel_exponent + 1):
        estimates = []
        for moving in range(8, rank + 1, 8):
            fixed = rank - moving
            moving_choices = moving**2 // 8
            lift_choices = (fixed + moving // 2) * (kernel_exponent - rank)
            exponent = 2 * (moving_choices + lift_choices) + relations * (kernel_exponent - moving)
            estimates.append(
                order_six_matrices(fixed) * unipotent_count(fixed, 1, other_order) * 2**exponent
            )
        total += kernel_bound(kernel_exponent, rank) * fitting.actions(rank, ((3, 2),)) * max(estimates)
    return total


def bounds(sylow_exponent, kernel_bound, quotient_bound):
    normal = 5 * sum(
        kernel_bound(sylow_exponent, rank) * (fitting.actions(rank, ODD_FACTORS) + 32**rank)
        for rank in range(1, sylow_exponent + 1)
    )
    full_fitting = 0
    for (exponent, generator_orders, relations), multiplicity in profiles().items():
        kernel_exponent = sylow_exponent - exponent
        full_fitting += 5 * multiplicity * sum(
            kernel_bound(kernel_exponent, rank)
            * fitting.actions(rank, ODD_FACTORS)
            * extension_weight(kernel_exponent, rank, generator_orders, relations)
            for rank in range(2, kernel_exponent + 1)
        )
    proper_sl = proper_nontrivial(sylow_exponent - 3, kernel_bound, 4, 3)
    proper_gl = proper_nontrivial(sylow_exponent - 4, kernel_bound, 2, 6)
    proper_trivial = 48**2 * 2**sylow_exponent * quotient_bound()
    return normal, full_fitting, proper_sl, proper_gl, proper_trivial


def main():
    from cofactor_three_m25 import bound as quotient_bound
    from cohomology_12288 import higman_lower
    from prime_odd_parts_m26 import kernel_bound

    components = bounds(23, kernel_bound, quotient_bound)
    upper = sum(components)
    numerator, denominator = higman_lower(18, 10)
    if not 0 < upper < 2**1163:
        raise AssertionError('The refined group count exceeded its exponent bound')
    if not 2**126 * upper * denominator < numerator:
        raise AssertionError('The refined group count exceeded its Higman allowance')
    print('Subgroup profiles', sorted(profiles().items()))
    print('Component exponents', [log2(value) for value in components])
    print('Order', 27 * 2**23, 'upper exponent', log2(upper))


if __name__ == '__main__':
    main()
