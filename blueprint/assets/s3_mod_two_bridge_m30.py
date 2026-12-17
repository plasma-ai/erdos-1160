"""Check the neither-normal comparison with mod-two multiplier bounds."""

from math import log2
from sys import argv
from unittest.mock import patch

from cohomology_12288 import higman_lower
from s3_early_bridge import extension_exponent
import s3_whole_layers as whole


def bounds(m):
    with patch.object(whole, 'extension_exponent', extension_exponent):
        return whole.bounds(m-3)


def bound(m):
    return sum(bounds(m).values())


if __name__ == '__main__':
    start = int(argv[1]) if len(argv) > 1 else 30
    stop = int(argv[2]) if len(argv) > 2 else 37
    for m in range(start, stop+1):
        d = (2*m-1)//3
        numerator, denominator = higman_lower(d, m-d)
        upper = bound(m)
        if 128*upper*denominator >= numerator:
            raise AssertionError(f'The neither-normal estimate exceeded 1/128 at m={m}')
        print(m, round(log2(upper), 9), round(log2(numerator)-log2(upper*denominator), 9),
              flush=True)
