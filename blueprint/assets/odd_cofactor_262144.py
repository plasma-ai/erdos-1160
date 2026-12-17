"""Use exact Sylow coset images for the odd cofactors 9 and 15."""

from collections import Counter
from functools import cache
from math import log2, prod

from screen_262144 import kernels
from cohomology_12288 import gl, prime_part
from elementary_central_burnside import partitions


def compose(left, right):
    return tuple(left[i] for i in right)


@cache
def power(permutation, exponent):
    result = tuple(range(len(permutation)))
    for _ in range(exponent):
        result = compose(result, permutation)
    return result


@cache
def element_order(permutation):
    identity = tuple(range(len(permutation)))
    return next(exponent for exponent in range(1, 17) if power(permutation, exponent) == identity)


def generated(generators):
    size = len(generators[0])
    known = {tuple(range(size))}
    pending = list(known)
    while pending:
        current = pending.pop()
        for generator in generators:
            candidate = compose(generator, current)
            if candidate not in known:
                known.add(candidate)
                pending.append(candidate)
    return frozenset(known)


def subgroups(group):
    trivial = frozenset((tuple(range(len(group[0]))),))
    generators = {trivial: ()}
    pending = [trivial]
    while pending:
        current = pending.pop()
        for element in group:
            if element in current:
                continue
            new_gens = generators[current] + (element,)
            candidate = generated(new_gens)
            if candidate not in generators:
                generators[candidate] = new_gens
                pending.append(candidate)
    return generators


def cyclic_index_two_presentation(subgroup):
    if len(subgroup) == 1:
        return (), 0
    first = max(subgroup, key=element_order)
    cyclic = generated((first,))
    if cyclic == subgroup:
        return (first,), 1
    assert 2 * len(cyclic) == len(subgroup)
    second = min(subgroup - cyclic, key=element_order)
    return (first, second), 3


def product9(x, y):
    a, b = x % 3, x // 3
    c, d = y % 3, y // 3
    return (a * c - b * d) % 3 + 3 * ((a * d + b * c) % 3)


def actions():
    for size, units, ranks in ((9, (1, 8), ((3, 1),)),
                               (15, (1, 2, 4, 7, 8, 11, 13, 14), ((3, 1), (5, 1)))):
        group = [tuple(k * x % size for x in range(size)) for k in units]
        frobenius = tuple(2 * x % size for x in range(size))
        yield size, group, frobenius, ranks
    multiply = tuple(product9(4, x) for x in range(9))
    conjugate = tuple(x % 3 + 3 * (-(x // 3) % 3) for x in range(9))
    group = sorted(generated((multiply, conjugate)))
    assert len(group) == 16
    yield 9, group, tuple(product9(2, x) for x in range(9)), ((3, 2),)


def cycles(permutation):
    unused = set(range(len(permutation)))
    while unused:
        first = min(unused)
        cycle = [first]
        image = permutation[first]
        while image != first:
            cycle.append(image)
            image = permutation[image]
        unused.difference_update(cycle)
        yield tuple(cycle)


@cache
def characters(frobenius):
    simple_types = tuple(cycles(frobenius))
    index = {x: position for position, cycle in enumerate(simple_types) for x in cycle}
    return simple_types, index


@cache
def profiles(degrees, dimension):
    if not degrees:
        return ((),) if not dimension else ()
    first, tail = degrees[0], degrees[1:]
    return tuple(
        (m,) + rest for m in range(dimension // first + 1)
        for rest in profiles(tail, dimension - m * first)
    )


@cache
def unipotent_count(dimension, degree, max_order):
    field = 2**degree
    group_order = gl(dimension, field)
    total = 0
    for partition in partitions(dimension):
        if partition and partition[-1] > max_order:
            continue
        multiplicities = Counter(partition)
        column_squares = sum(sum(block >= j for block in partition)**2
                             for j in range(1, max(partition, default=0) + 1))
        centralizer = field**(column_squares - sum(m*m for m in multiplicities.values()))
        centralizer *= prod(gl(m, field) for m in multiplicities.values())
        total += group_order // centralizer
    return total


@cache
def linear_choices(frobenius, generator, profile):
    simple_types, index = characters(frobenius)
    type_permutation = tuple(index[generator[cycle[0]]] for cycle in simple_types)
    if any(multiplicity != profile[i] for multiplicity, i in zip(profile, type_permutation)):
        return 0
    moving = prod(gl(multiplicity, 2**len(simple))
                  for simple, multiplicity in zip(simple_types[1:], profile[1:]))
    fixed = unipotent_count(profile[0], 1, element_order(generator))
    return moving * fixed


def group_bound(b, sylow, frobenius, ranks):
    types, _ = characters(frobenius)
    degrees = tuple(map(len, types))
    total = sum(kernels(b, d) * len(sylow)**d for d in range(1, b + 1))
    for quotient in subgroups(sylow):
        quotient_exponent = len(quotient).bit_length() - 1
        n = b - quotient_exponent
        generators, relation_count = cyclic_index_two_presentation(quotient)
        for d in range(2, n + 1):
            extension = 0
            for profile in profiles(degrees, d):
                fixed = profile[0]
                if fixed == d:
                    continue
                linear = prod(linear_choices(frobenius, gen, profile) for gen in generators)
                if linear == 0:
                    continue
                automorphism_lifts = len(generators) * sum(profile) * (n - d)
                relation_lifts = relation_count * (fixed + n - d)
                extension = max(extension, linear * 2**(automorphism_lifts + relation_lifts))
            action_count = prod(prime_part(gl(d), p)**generators_needed
                                for p, generators_needed in ranks)
            total += kernels(n, d) * action_count * extension
    return total


def bounds(b=14):
    result = {}
    for cofactor, sylow, frobenius, ranks in actions():
        result[cofactor] = result.get(cofactor, 0) + group_bound(b, sylow, frobenius, ranks)
    return {odd * 2**b: value for odd, value in result.items()}


if __name__ == '__main__':
    for order, value in bounds().items():
        print(order, value, log2(value))
