"""Orders of nonabelian simple groups and their outer automorphism groups below 2^29."""

from math import factorial, gcd, isqrt, prod


def simple_orders():
    limit = 2**29
    types = []

    def add(order, outer):
        if order < limit:
            types.append((order, outer))

    # Alternating groups. Count A5 and A6 here, and A8 instead of PSL(4,2).
    for n in range(5, 13):
        add(factorial(n) // 2, 4 if n == 6 else 2)

    # PSL(2,q) has order at least q(q^2-1)/2. This already exceeds the
    # limit at q = 1025. Every other family here grows faster.
    for p in range(2, 1025):
        if any(p % i == 0 for i in range(2, isqrt(p) + 1)):
            continue
        q, f = p, 1
        while q <= 1024:
            if q >= 7 and q != 9:
                d = gcd(2, q - 1)
                add(q * (q**2 - 1) // d, d * f)

            # Linear and unitary types. PSL(3,2) is PSL(2,7),
            # PSU(3,2) is not simple and PSU(4,2) is PSp(4,3).
            for sign in (1, -1):
                for n in range(3, 6):
                    if q == 2 and n in (3, 4):
                        continue
                    d = gcd(n, q - sign)
                    order = q**(n * (n - 1) // 2) * prod(q**i - sign**i for i in range(2, n + 1))
                    add(order // d, 2 * d * f)

            # PSp(4,2)' is A6. In rank three only Sp(6,2) fits.
            if q > 2:
                d = gcd(2, q - 1)
                add(q**4 * (q**2 - 1) * (q**4 - 1) // d, 2 * f)
            if p == 2 and f >= 3 and f % 2:
                add(q**2 * (q**2 + 1) * (q - 1), f)
            if q >= 3:
                add(q**6 * (q**6 - 1) * (q**2 - 1), f * (2 if p == 3 else 1))
            q *= p
            f += 1

    # Sp(6,2), the orthogonal groups of dimension eight over F2,
    # the triality group at q = 2 and the Tits group.
    add(2**9 * 3 * 15 * 63, 1)
    add(2**12 * 15 * 3 * 15 * 63, 6)
    add(2**12 * 17 * 3 * 15 * 63, 2)
    add(2**12 * (2**8 + 2**4 + 1) * 63 * 3, 3)
    add(17971200, 2)

    # Mathieu groups, J1, J2, J3 and Higman--Sims.
    for order, outer in ((7920, 1), (95040, 2), (443520, 2), (10200960, 1),
                         (244823040, 1),
                         (175560, 1), (604800, 2), (50232960, 2), (44352000, 2)):
        add(order, outer)
    return sorted(types)
