"""Read the finite rank generator output as integer exponent bounds."""

from sys import stdin


def read_ranks(upper):
    ranks = {(n,d): (quarter_bits+3)//4 for n,d,quarter_bits in
             (map(int, line.split()) for line in stdin)}
    expected = {(n,d) for n in range(1, upper+1) for d in range(1,n+1)}
    if ranks.keys() != expected:
        raise AssertionError('The finite rank table omits a kernel rank')
    return ranks
