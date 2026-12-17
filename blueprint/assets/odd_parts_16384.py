from math import prod

from horn_counts import horn_counts


rows = horn_counts()


def group_count(order):
    nonsolvable, solvable = rows[order - 1][:2]
    assert min(nonsolvable, solvable) >= 0
    return nonsolvable + solvable


def linear_order(rank, prime):
    return prod(prime**rank - prime**i for i in range(rank))


def prime_part(number, prime):
    part = 1
    while number % prime == 0:
        number //= prime
        part *= prime
    return part


def action_count(rank, prime_exponents):
    return prod(prime_part(linear_order(rank, 2), p)**a for p, a in prime_exponents)


def kernel_count(exponent, rank):
    if rank == exponent:
        return 1
    if rank == exponent - 1:
        return min(group_count(2**exponent), (rank // 2 + 1) * 2**rank)
    return group_count(2**exponent)


def nontrivial_bound(exponent, prime_exponents, degree, generators, relations):
    total = 0
    for rank in range(degree, exponent + 1):
        powers = []
        for moving in range(degree, rank + 1):
            fixed = rank - moving
            u = fixed**2 + moving**2 // degree + (fixed + moving // degree) * (exponent - rank)
            v = exponent - moving
            powers.append(generators * u + relations * v)
        total += kernel_count(exponent, rank) * action_count(rank, prime_exponents) * 2**max(powers)
    return total


def full_fitting_bound(exponent, prime_exponents, degree, odd_groups, aut_two_part):
    total = group_count(2**exponent) * (action_count(exponent, prime_exponents) + aut_two_part**exponent)
    for j in range(1, min(exponent, aut_two_part.bit_length() - 1) + 1):
        total += aut_two_part**j * nontrivial_bound(exponent - j, prime_exponents, degree, j, j * (j + 1) // 2)
    return odd_groups * total


def proper_fitting_63(exponent=8):
    trivial = 3 * 12**(exponent + 1) * group_count(3 * 2**exponent)
    nontrivial = sum(
        3 * 12**(j + 1) * nontrivial_bound(exponent - j, ((3, 1), (7, 1)), 2, j + 1, (j + 1) * (j + 2) // 2)
        for j in range(3)
    )
    return trivial + nontrivial


def proper_fitting_81(exponent=7):
    outer_order = linear_order(3, 3)
    outer_two_part = prime_part(outer_order, 2)
    trivial = 27 * outer_two_part**exponent * outer_order * group_count(3 * 2**exponent)
    nontrivial = sum(
        27 * outer_two_part**j * outer_order * nontrivial_bound(exponent - j, ((3, 3),), 2, j + 1, (j + 1) * (j + 2) // 2)
        for j in range(2, 6)
    )
    return group_count(27) * (trivial + nontrivial)


assert rows[16128 - 1][0] == 3116
bounds = {
    8748: 2 * group_count(2187) * prime_part(linear_order(7, 3), 2)**2
    + group_count(729) * prime_part(linear_order(6, 3), 2) * 3**48,
    10368: full_fitting_bound(7, ((3, 4),), 2, group_count(81), 2**9) + proper_fitting_81(),
    12544: full_fitting_bound(8, ((7, 2),), 3, 2, 2**5),
    13122: group_count(6561) * prime_part(linear_order(8, 3), 2),
    16000: full_fitting_bound(7, ((5, 3),), 4, 5, 2**7),
    16128: full_fitting_bound(8, ((3, 2), (7, 1)), 2, 2, 2**5) + proper_fitting_63() + 3116,
}
assert max(bounds.values()) < 2**103


if __name__ == "__main__":
    for order, bound in bounds.items():
        print(order, bound)
