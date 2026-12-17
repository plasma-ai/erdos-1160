"""Compare the seven small odd parts using finite kernel exponents."""

from fractions import Fraction as F

from middle_solvable_shells import higman, kernel_bounds
from solvable_cofactors_9_15 import check as check_nine_fifteen


def logarithm(n):
    return (n-1).bit_length()


def main():
    bounds = kernel_bounds()
    def pure(n):
        if n == 0:
            return F(0)
        elementary = F(n**3,8) + n.bit_length()
        return min(elementary, bounds.get(n, elementary))

    terms = (
        ("5 or 7 normal", 3, lambda n: 2*n+1),
        ("5 or 7 neither normal with j=1", 4, lambda n: F(n*n,2)+2*n+6),
        ("5 neither normal with j=2", 5, lambda n: F(3*n*n,4)+2*n+8+3*logarithm(n+1)),
        ("11 or 13 normal", 4, lambda n: 2*n+1),
        ("11 or 13 neither normal with j=1", 5, lambda n: F(n*n,2)+2*n+6),
        ("13 neither normal with j=2", 6,
         lambda n: F(3*n*n,4)+2*n+8+3*logarithm(n+1)),
    )
    failures = {}
    for name, shift, weight in terms:
        last = 25
        # The margin leaves at least six bits after summing over kernel orders.
        for m in range(26,332):
            cutoff = m-shift
            exponent = max(pure(n)+weight(n) for n in range(cutoff+1))
            if exponent + logarithm(cutoff+1) + 6 >= higman(m):
                last = m
        failures[name] = last
        print(f"{name}: first sufficient m {last+1}")

    assert all(m < 99 for m in failures.values())
    check_nine_fifteen()
    assert 10*F(1, 64) + F(1, 32) < F(1, 4)


if __name__ == "__main__":
    main()
