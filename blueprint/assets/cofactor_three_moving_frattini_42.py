"""Check the odd-part-three comparison from exponent 42."""

from fractions import Fraction as F
from functools import cache
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from cohomology_12288 import higman_lower
from cofactors_9_15_repaired_finite import BITS, higman, summed, upper_int
from s3_sylow_cycle_weights import fixed_block_weight, inversion_pairs, moving_counts



def rank_table():
    source = Path(__file__).with_name('ordinary_depth_fixed_multiplicity.cpp')
    with TemporaryDirectory() as directory:
        verifier = Path(directory) / 'ordinary_rank'
        run(['c++', '-std=c++17', '-O3', '-Werror', str(source), '-o', str(verifier)], check=True)
        output = run([str(verifier), '19', '56'], capture_output=True,
                     text=True, check=True).stdout
    ranks = {}
    for row in output.splitlines():
        n, d, upper, *_ = map(int, row.split())
        ranks[n, d] = F(upper, 4)
    if ranks.keys() != {(n, d) for n in range(19, 57) for d in range(1, n+1)}:
        raise AssertionError('The rank computation did not produce every finite kernel row')
    return ranks


def bits(value):
    return (value**BITS-1).bit_length()


@cache
def ordinary_involution_weight(n,d):
    return 2**((d+1)*(n-d))*fixed_block_weight(d)


def finite_terms(ranks, relative_neither_minimum=0):
    terms=[]
    for n in range(57):
        if n>=2:
            fixed_order=n-2
            for fixed_rank in range(fixed_order+1):
                crude=F(fixed_order*fixed_rank*(fixed_order-fixed_rank),2)
                kernel=min(crude,ranks.get((fixed_order,fixed_rank),crude))
                act=ordinary_involution_weight(fixed_order,fixed_rank)
                labels=24*(1+2**fixed_order)
                terms.append((n+3,upper_int(BITS*kernel)+bits(labels*act),(n,fixed_rank,'fixed')))
        for d in range(n+1):
            w=n-d
            elementary=F(n*d*w,2)
            kernel=min(elementary,ranks.get((n,d),elementary))
            if not (d>=40 and 5*w<=3*d):
                terms.append((n+2,upper_int(BITS*(kernel+d+1)),(n,d,'normal')))
            if d < 2 or (d >= relative_neither_minimum and d >= 2*w+5):
                continue
            count=0
            for moving,alpha in enumerate(moving_counts(d)):
                if not moving:
                    continue
                act=alpha*inversion_pairs(n,d,moving)
                if moving==1:
                    act=act>> (2*(d-1)) if w>=2 else 0
                count+=act
            if count:
                terms.append((n+3,upper_int(BITS*kernel)+bits(count),(n,d,'moving')))
    return terms


def compare(ranks=None):
    terms = finite_terms(rank_table() if ranks is None else ranks)
    gaps = []
    for m in range(44,60):
        upper = summed([exponent for first,exponent,_ in terms if first<=m])
        gap = higman(m)-F(upper,BITS)
        if gap<=6:
            raise AssertionError(f'The finite odd-part-three bound fails at m={m}')
        gaps.append((gap,m))
    upper_42 = summed([exponent for first,exponent,_ in terms if first<=42])
    numerator, denominator = higman_lower(27, 15)
    gap_42 = 4719-F(upper_42,BITS)
    if numerator < denominator << 4719 or gap_42 <= 5:
        raise AssertionError('The exponent-42 exact Higman comparison fails')
    upper_43 = summed([exponent for first,exponent,_ in terms if first<=43])
    numerator, denominator = higman_lower(28, 15)
    gap_43 = 5084-F(upper_43,BITS)
    if numerator < denominator << 5084 or gap_43 < F(17,4):
        raise AssertionError('The exponent-43 exact Higman comparison fails')
    if 7**4 <= 2**11:
        raise AssertionError('The exponent-43 absolute fraction fails')
    remainder = F(10,2**56)+F(2,2**50)+F(1,192)+F(1,2**27)+F(41,2**33)+F(4,63)
    if remainder+F(7,128)>=F(1,8) or remainder+F(1,64)>=F(1,8):
        raise AssertionError('The total budget fails')
    print('Exponent 42 absolute gap from the Higman construction',gap_42)
    print('Exponent 43 absolute gap from the Higman construction',gap_43)
    print('Least absolute gap from J(m) and exponent',*min(gaps))


if __name__ == '__main__':
    compare()
