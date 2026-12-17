"""Evaluate the small odd cofactors with kernel bounds for each lower central layer."""

from fractions import Fraction
from exceptions_19_22_rank import kernels
from cohomology_12288 import gl, higman_lower, prime_part
from cofactors_15_45 import small_cofactor_bound
from cofactors_5_9_27 import bound_5
from prime_odd_parts_m25 import neither_normal_seven
from odd_cofactor_262144 import unipotent_count


def prime_bound(p, a):
    if p == 5:
        return bound_5(kernels, sylow_exponent=a)
    normal = sum(
        kernels(a, d) * (prime_part(p - 1, 2) ** d + prime_part(gl(d), p))
        for d in range(1, a + 1)
    )
    if p == 7:
        return normal + neither_normal_seven(a, kernels)
    if p == 3:
        return normal
    order = {11: 10, 13: 12}[p]
    total = normal
    for j in range(1, prime_part(p - 1, 2).bit_length()):
        n = a - j
        for d in range(order, n + 1):
            for k in range(1, d // order + 1):
                f = d - order * k
                total += (
                    kernels(n, d)
                    * prime_part(gl(d), p)
                    * 2 ** (j - 1)
                    * gl(k, 2**order)
                    * unipotent_count(f, 1, 2**j)
                    * 2 ** ((f + k + 1) * (n - d) + f)
                )
    return total


def main():
    for m in range(19, 23):
        for h in (3, 5, 7, 9, 11, 13, 15):
            a = m - h.bit_length()
            coset = (
                prime_bound(h, a)
                if h not in (9, 15)
                else small_cofactor_bound(h, a, kernels)
            )
            d = (2 * m - 1) // 3
            lower = Fraction(*higman_lower(d, m - d))
            assert 8 * coset < lower
            print(m, h, (coset - 1).bit_length(), flush=True)


if __name__ == "__main__":
    main()
