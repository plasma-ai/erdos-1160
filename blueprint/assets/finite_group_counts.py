from math import prod

from horn_counts import horn_counts


def general_linear_order(dimension, field_size):
    return prod(field_size**dimension - field_size**i for i in range(dimension))


def gaussian_binomial(dimension, rank):
    if rank == 0:
        return 1
    numerator = prod(2**dimension - 2**i for i in range(rank))
    denominator = general_linear_order(rank, 2)
    assert numerator % denominator == 0
    return numerator // denominator


def involution_count(dimension):
    return sum(
        gaussian_binomial(dimension, rank)
        * gaussian_binomial(dimension - rank, rank)
        * general_linear_order(rank, 2)
        for rank in range(dimension // 2 + 1)
    )


rows = horn_counts()
assert len(rows) >= 4095
known = {}
unknown = []
for order, row in enumerate(rows[:4095], 1):
    nonsolvable, solvable = row[:2]
    if min(nonsolvable, solvable) < 0:
        unknown.append(order)
    else:
        known[order] = solvable + nonsolvable
assert unknown == [2048, 3072]
assert known[1024] == 49_487_367_289
assert known[1536] == 408_641_062

largest_extension_bound, largest_rank, largest_multiplicity = max(
    (
        involution_count(a) * general_linear_order(r, 4) * 2 ** ((a + r) * (9 - d) + a + 9 - d),
        d,
        r,
    )
    for d in range(2, 10)
    for r in range(1, d // 2 + 1)
    for a in (d - 2 * r,)
)

three_part = 1
general_linear = general_linear_order(10, 2)
while general_linear % 3 == 0:
    general_linear //= 3
    three_part *= 3
assert three_part == 729

bound_3072 = (three_part + 1 + 2**10) * known[1024] + largest_extension_bound * known[1536]

surjections = prod(2**28 - 2**i for i in range(5))
isomorphism_orbit_bound = general_linear_order(7, 2) * general_linear_order(5, 2)
assert surjections > 2**66 * isomorphism_orbit_bound
assert max(known.values()) < 2**66
assert bound_3072 < 2**66

print("Unknown orders below 4096", unknown)
print("Maximum exact table value below 4096", max(known.values()))
print("Largest multiplicity bound and ranks", largest_extension_bound, largest_rank, largest_multiplicity)
print("Upper bound for order 3072", bound_3072)
print("Lower bound for order 4096", (surjections + isomorphism_orbit_bound - 1) // isomorphism_orbit_bound)
