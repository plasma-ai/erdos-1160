"""Check the cumulative class-two bound for orders with odd part three."""

from fractions import Fraction
from functools import cache

from cohomology_12288 import gaussian, gl, higman_lower, prime_part
from effective_frattini_class_two import leading


def lower_exponent(m):
    return leading(m) + Fraction(2, 9) * m - 2


def invariant_subspaces(dimension, rank, width):
    total = 0
    for image in range(min(rank, width // 2) + 1):
        if width - image <= dimension - rank:
            total += (
                gaussian(rank, image)
                * gaussian(dimension - rank - image, width - 2 * image)
                * 2 ** (image * (dimension - rank - width + image))
            )
    return total


@cache
def shear_orbits(d, w):
    dimension = d * (d + 1) // 2
    if w > dimension:
        return 0
    left = d // 2
    right = d - left
    total = 0
    for rank in range(left + 1):
        size = gaussian(left, rank) * gaussian(right, rank) * gl(rank)
        total += size * invariant_subspaces(dimension, rank * (d - rank), w)
    count, remainder = divmod(total, 2 ** (left * right))
    assert remainder == 0
    return count


def normal_bound(m):
    return sum(
        shear_orbits(d, r - d) * (2**d + prime_part(gl(d), 3))
        for r in range(m - 1)
        for d in range(r + 1)
    )


def verify_finite():
    for m in range(21, 30):
        d = (2 * m - 1) // 3
        lower_numerator, lower_denominator = higman_lower(d, m - d)
        upper = normal_bound(m)
        lower_floor = lower_exponent(m).__floor__()
        assert lower_numerator >= lower_denominator * 2**lower_floor
        assert upper * 2**8 < 2**lower_floor
        print(f"m={m}, normal bound bit length={upper.bit_length()}, floor J={lower_floor}")


def verify_tail():
    assert 3**15 < 2**24
    normal_gap = lambda m: (
        lower_exponent(m) - leading(m - 2) - Fraction(56, 5) * (m - 2) - 1
    )
    # At m=30, log2(m-1) < 5. Its next increment is below 1.
    assert normal_gap(30) > 7
    assert normal_gap(31) - normal_gap(30) > 1

    neither_gap = lambda m: (
        lower_exponent(m) - Fraction(2, 27) * (m - 3) ** 3 - 2 * (m - 3) - 1
    )
    # At m=21, log2(19) < 17/4. Each next log2 increment is below 1.
    assert 19**4 < 2**17
    assert neither_gap(21) - 5 * Fraction(17, 4) > 2
    assert neither_gap(22) - neither_gap(21) > 5

    print("Cumulative normal and neither-normal bounds are each below 2^(J(m)-2).")


if __name__ == "__main__":
    verify_finite()
    verify_tail()
