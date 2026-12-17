"""Exact upper bounds for ten additional orders below 32768."""

from odd_parts_16384 import bounds as previous_bounds
from odd_parts_16384 import (
    full_fitting_bound,
    group_count,
    linear_order,
    prime_part,
    proper_fitting_63,
    proper_fitting_81,
    rows,
)


def odd_core_bound(prime, prime_exponent, two_exponent):
    quotient_prime_part = prime_part(linear_order(two_exponent, 2), prime)
    max_exponent = 0
    while quotient_prime_part > 1:
        max_exponent += 1
        quotient_prime_part //= prime
    upper_bound = 0
    for j in range(min(prime_exponent, max_exponent) + 1):
        k = prime_exponent - j
        quotient_order = 2**two_exponent * prime**j
        quotient_count = previous_bounds.get(quotient_order)
        if quotient_count is None:
            quotient_count = group_count(quotient_order)
        outer_two_part = prime_part(linear_order(k, prime), 2)
        actions = outer_two_part**two_exponent * prime**(k * k * j)
        extension_choices = prime**(k * j * (j + 1) // 2)
        upper_bound += group_count(prime**k) * quotient_count * actions * extension_choices
    return upper_bound


assert rows[32256 - 1][0] == 38267
bounds = {
    17496: odd_core_bound(3, 7, 3),
    19683: 5937876645,
    20736: full_fitting_bound(8, ((3, 4),), 2, group_count(81), 2**9) + proper_fitting_81(8),
    23328: odd_core_bound(3, 6, 5),
    25000: odd_core_bound(5, 5, 3),
    25088: full_fitting_bound(9, ((7, 2),), 3, 2, 2**5),
    26244: odd_core_bound(3, 8, 2),
    31104: odd_core_bound(3, 5, 7),
    32000: full_fitting_bound(8, ((5, 3),), 4, 5, 2**7),
    32256: full_fitting_bound(9, ((3, 2), (7, 1)), 2, 2, 2**5) + proper_fitting_63(9) + 38267,
}
assert max(bounds.values()) < 2**136


if __name__ == "__main__":
    for order, bound in bounds.items():
        print(order, bound)
