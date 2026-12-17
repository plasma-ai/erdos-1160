"""Bound exponent-two class-two group counts with a shear and permutation subgroup."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb, factorial, lcm, prod


def partitions(n, minimum=1):
    if n == 0:
        yield ()
    for part in range(minimum, n + 1):
        for rest in partitions(n - part, part):
            yield (part,) + rest


@cache
def gaussian(n, k, q):
    numerator = prod(q ** (n - i) - 1 for i in range(k))
    denominator = prod(q ** (k - i) - 1 for i in range(k))
    return numerator // denominator


def bits(value):
    while value:
        bit = value & -value
        yield bit.bit_length() - 1
        value -= bit


def apply(columns, value):
    result = 0
    for index in bits(value):
        result ^= columns[index]
    return result


def rank(columns):
    basis = {}
    for column in columns:
        while column:
            lead = column.bit_length()
            if lead not in basis:
                basis[lead] = column
                break
            column ^= basis[lead]
    return len(basis)


def divide_polynomial(numerator, denominator):
    quotient = 0
    while numerator.bit_length() >= denominator.bit_length():
        shift = numerator.bit_length() - denominator.bit_length()
        quotient ^= 1 << shift
        numerator ^= denominator << shift
    return quotient, numerator


@cache
def odd_order_factors(order):
    factors = []
    value = (1 << order) | 1
    degree = 1
    while 2 * degree <= value.bit_length() - 1:
        for middle in range(1 << (degree - 1)):
            candidate = (1 << degree) | (middle << 1) | 1
            quotient, remainder = divide_polynomial(value, candidate)
            if not remainder:
                # Lower degrees have already been removed. The input is square-free.
                factors.append((candidate, degree))
                value = quotient
        degree += 1
    if value != 1:
        factors.append((value, value.bit_length() - 1))
    return factors


def form_columns(matrix):
    d = len(matrix)
    pairs = tuple(combinations(range(d), 2))
    pair_index = {pair: d + i for i, pair in enumerate(pairs)}

    def square(value):
        return value | sum(1 << pair_index[pair] for pair in combinations(bits(value), 2))

    columns = [square(column) for column in matrix]
    for i, j in pairs:
        columns.append(square(matrix[i] ^ matrix[j]) ^ columns[i] ^ columns[j])
    return columns


def primary_columns(matrix, polynomial):
    degree = polynomial.bit_length() - 1
    for i in range(len(matrix)):
        value = 1 << i
        for j in range(degree - 1, -1, -1):
            value = apply(matrix, value)
            if (polynomial >> j) & 1:
                value ^= 1 << i
        yield value


def primary_block_counts(matrix, polynomial, degree):
    primary = tuple(primary_columns(matrix, polynomial))
    power = primary
    previous = len(matrix)
    counts = []
    while True:
        current = rank(power)
        if current == previous:
            return tuple(counts)
        assert (previous - current) % degree == 0
        counts.append((previous - current) // degree)
        previous = current
        power = tuple(apply(primary, column) for column in power)


@cache
def primary_poly(columns, q, cutoff):
    counts = [0] * (cutoff + 1)

    def add(index, next_column, dimension, multiplicity):
        if index < 0:
            counts[dimension] += multiplicity
            return
        size = columns[index]
        for column in range(next_column, min(size, cutoff - dimension) + 1):
            choices = q ** (next_column * (size - column))
            choices *= gaussian(size - next_column, column - next_column, q)
            add(index - 1, column, dimension + column, multiplicity * choices)

    add(len(columns) - 1, 0, 0, 1)
    return counts


def fixed_subspaces(matrix, odd_order, codimension):
    form = form_columns(matrix)
    result = [1] + [0] * codimension
    for polynomial, degree in odd_order_factors(odd_order):
        if degree > codimension:
            continue
        columns = primary_block_counts(form, polynomial, degree)
        factor = primary_poly(columns, 2**degree, codimension // degree)
        result = [
            sum(result[i - j * degree] * factor[j] for j in range(i // degree + 1))
            for i in range(codimension + 1)
        ]
    return result[codimension]


def orbit_count(d, codimension):
    total = 0
    for cycles in partitions(d - 1):
        counts = Counter(cycles)
        lengths = sorted(counts)
        placements = {}
        offset = 0
        permutation = []
        for length in cycles:
            placements.setdefault(length, []).append(offset)
            permutation.extend(1 << j for j in range(offset + 1, offset + length))
            permutation.append(1 << offset)
            offset += length
        odd_order = lcm(*(length // (length & -length) for length in cycles))
        perm_choices = factorial(d - 1) // prod(
            length**count * factorial(count) for length, count in counts.items()
        )
        shear_per_parity = 2 ** (d - 1 - len(cycles))
        for odd_counts in product(*(range(counts[length] + 1) for length in lengths)):
            shear = 0
            parity_choices = 1
            for length, odd_count in zip(lengths, odd_counts):
                shear |= sum(1 << j for j in placements[length][:odd_count])
                parity_choices *= comb(counts[length], odd_count)
            matrix = permutation + [(1 << (d - 1)) | shear]
            total += perm_choices * shear_per_parity * parity_choices * fixed_subspaces(
                matrix, odd_order, codimension
            )
    quotient, remainder = divmod(total, 2 ** (d - 1) * factorial(d - 1))
    assert not remainder
    return quotient


if __name__ == "__main__":
    for d in (7, 8, 9, 10, 11):
        print(d, orbit_count(d, 13 - d))
