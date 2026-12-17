"""Compare the odd-part 15 subtotal at the smaller exponents."""

from fractions import Fraction

from nonsolvable_cofactor_twenty_one_small import PRECISION, cumulative_bound
from nonsolvable_rank_input import read_ranks


def main():
    ranks = read_ranks(125)
    quotients = ((6, 5, 1), (7, 5, 3))
    for lower, upper in ((8, 19), (33, 131)):
        worst = (0, 0)
        for m in range(lower, upper + 1):
            total = cumulative_bound(m, quotients, ranks)
            assert total < 2**(PRECISION - 8), f'The odd-part 15 bound fails at m={m}'
            worst = max(worst, (total, m))
        print(f'Maximum ratio bound for m={lower}..{upper} is '
              f'{Fraction(worst[0], 2**PRECISION)} at m={worst[1]}')


if __name__ == '__main__':
    main()
