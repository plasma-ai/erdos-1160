from math import prod

from finite_group_counts import general_linear_order, rows


def prime_part(n, prime):
    part = 1
    while n % prime == 0:
        n //= prime
        part *= prime
    return part


def number_of_actions(rank, odd_prime_exponents):
    linear_order = general_linear_order(rank, 2)
    return prod(prime_part(linear_order, p) ** exponent for p, exponent in odd_prime_exponents)


known = {}
unknown = []
for order, row in enumerate(rows[:8191], 1):
    nonsolvable, solvable = row[:2]
    if min(nonsolvable, solvable) < 0:
        unknown.append(order)
    else:
        known[order] = nonsolvable + solvable

rank_at_1024 = (1, 9121, 780707, 8055007, 745221348, 48006401770, 726896356, 2965, 13, 1)
assert sum(rank_at_1024) == known[1024]
upper_at_2048 = sum(
    number * 2 ** (rank * (rank + 1) // 2 + rank * (10 - rank))
    for rank, number in enumerate(rank_at_1024, 1)
)
two_group_upper = [known[2**exponent] for exponent in range(11)] + [upper_at_2048]


def kernel_count(exponent, rank):
    if exponent == 10:
        return rank_at_1024[rank - 1]
    if rank == exponent:
        return 1
    if rank == exponent - 1:
        return min(two_group_upper[exponent], (rank // 2 + 1) * 2**rank)
    return two_group_upper[exponent]


def nontrivial_kernel_actions(exponent, odd_prime_exponents, degree, generators, relations):
    total = 0
    for rank in range(degree, exponent + 1):
        exponents = []
        for moving in range(degree, rank + 1):
            fixed = rank - moving
            centralizer = (
                fixed**2 + moving**2 // degree + (fixed + moving // degree) * (exponent - rank)
            )
            fixed_elements = exponent - moving
            exponents.append(generators * centralizer + relations * fixed_elements)
        total += kernel_count(exponent, rank) * number_of_actions(rank, odd_prime_exponents) * 2**max(exponents)
    return total


def ordinary_bound(two_exponent, odd_prime_exponents, degree, odd_group_count, aut_two_part, generator_cap):
    bound = two_group_upper[two_exponent] * (
        number_of_actions(two_exponent, odd_prime_exponents) + aut_two_part**two_exponent
    )
    for j in range(1, min(aut_two_part.bit_length() - 1, two_exponent) + 1):
        generators = min(j, generator_cap)
        relations = j * (j + 1) // 2
        stabilizers = aut_two_part**generators
        bound += stabilizers * nontrivial_kernel_actions(
            two_exponent - j, odd_prime_exponents, degree, generators, relations
        )
    return odd_group_count * bound


assert [n for n in unknown if n.bit_count() != 1] == [3072, 4608, 5120, 6144, 6400, 6912, 7168, 7680]
bounds = {
    3072: ordinary_bound(10, ((3, 1),), 2, 1, 2, 1),
    4608: ordinary_bound(9, ((3, 2),), 2, 2, 16, 2),
    5120: ordinary_bound(10, ((5, 1),), 4, 1, 4, 2),
    6144: ordinary_bound(11, ((3, 1),), 2, 1, 2, 1),
    6400: ordinary_bound(8, ((5, 2),), 4, 2, 32, 5),
    6912: ordinary_bound(8, ((3, 3),), 2, 5, 32, 5),
    7168: ordinary_bound(10, ((7, 1),), 3, 1, 2, 1),
    7680: ordinary_bound(9, ((3, 1), (5, 1)), 2, 1, 8, 2) + rows[7679][0],
}
assert rows[7679][0] == 99_926
bounds[6912] += nontrivial_kernel_actions(5, ((3, 2),), 2, 2, 12)
bounds[6912] += nontrivial_kernel_actions(4, ((3, 2),), 2, 3, 18)
bounds[6912] += known[768] * 48**9 * 9

surjections = prod(2**36 - 2**i for i in range(5))
orbit_bound = general_linear_order(8, 2) * general_linear_order(5, 2)
assert surjections > 2**94 * orbit_bound
assert max(known.values()) < 2**94
assert max(bounds.values()) < 2**94
assert upper_at_2048 < 2**94

print("Upper bound for order 2048", upper_at_2048)
print("Peak known table entry below 8192", max(known.values()))
print("Lower bound for order 8192", (surjections + orbit_bound - 1) // orbit_bound)
for order, bound in bounds.items():
    print(f"Upper bound for order {order}", bound)
