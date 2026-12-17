"""Count the rank-twelve, class-three seeds with slack two and first rank two."""

from math import comb, log2

from normal_rank_ten_m25 import extension_exponent


def bound(rank=12):
    abelianization = rank + 2
    derived = 8
    dimension = comb(rank + 1, 2)

    first = 2
    elementary_lift = extension_exponent(abelianization + 2, rank, 2, 2, first)
    elementary = 2 * 2**(2 * dimension + (derived - 2) * elementary_lift)

    cyclic_four_lift = extension_exponent(abelianization + 3, rank, 3, 2, first)
    second = derived - 3
    cyclic_four = 2**(2 * dimension + 3 + second * (1 + cyclic_four_lift))
    return elementary + cyclic_four


if __name__ == '__main__':
    total = bound()
    if total >= 2**650:
        raise AssertionError('The class-three seed count exceeded its comparison allowance')
    print('Rank-two slack-two seed exponent', log2(total))
