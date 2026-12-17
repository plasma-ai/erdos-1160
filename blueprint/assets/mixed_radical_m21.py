"""Short-presentation nonsolvable bounds for three exceptional m=21 orders."""

from cohomology_12288 import gl, prime_part
from minimal_normal_65536 import factors
from screen_1048576 import group_bound

# Each row records the quotient order, multiplicity, two-generator relation
# count, and order of the marked generator if one is used.
QUOTIENTS = {
    1228800: ((60, 1, 3, 3), (120, 1, 5, None)),
    1474560: (
        (60, 1, 3, 5), (120, 1, 5, 5), (360, 1, 5, None),
        (720, 3, 5, None), (1440, 1, 5, None),
    ),
    2064384: ((168, 1, 4, 7), (336, 1, 4, None), (504, 1, 4, None)),
}
CAPS = {1228800: 474, 1474560: 460, 2064384: 448}


def bound_components(order):
    for quotient, copies, relations, marked in QUOTIENTS[order]:
        radical = order // quotient
        factorization = factors(radical)
        rank_cap = sum(factorization.values())
        if marked is None:
            extensions = radical**(2 * rank_cap + relations)
        else:
            odd_prime, = set(factorization) - {2}
            assert factorization[odd_prime] == 1
            assert odd_prime % marked and (odd_prime - 1) % marked
            actions = prime_part(gl(factorization[2]), marked)
            extensions = actions * radical**(rank_cap + relations - 1)
        yield quotient, copies * group_bound(radical) * extensions


def bounds():
    values = {}
    for order, exponent in CAPS.items():
        values[order] = sum(value for _, value in bound_components(order))
        assert values[order] < 2**exponent
    return values


if __name__ == '__main__':
    for order, value in bounds().items():
        print(order, value.bit_length(), value)
