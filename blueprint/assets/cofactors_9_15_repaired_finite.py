"""Check the finite marked-Sylow comparison for odd parts nine and fifteen."""

from fractions import Fraction as F
from functools import cache
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from middle_solvable_rank_split import BITS, higman, summed, upper_int

ROOT = Path(__file__).resolve().parent


@cache
def coefficient(x):
    return F(((x**128-1).bit_length()),16)


def marked(a,d,relative):
    best = F(0)
    for j in range(1,min(a,4)+1):
        n = a-j
        for r in range(1,min(j,d,2)+1):
            u = min(n,d+(r>1))
            for d0 in range(max(0,d-r),n+1):
                module = min(F(11*d0,4),coefficient(d0+1))
                weight = j*d + d0*(u+n-d0) + module
                if relative:
                    weight += (d-r)*r
                best = max(best,weight)
    return best+9


def rank_table(limit):
    with TemporaryDirectory() as directory:
        source = ROOT / 'ordinary_depth_defined_rank_bounds.cpp'
        verifier = Path(directory) / 'rank_bounds'
        run(['c++', '-std=c++17', '-O3', '-Werror', str(source), '-o', str(verifier)], check=True)
        output = run([str(verifier), '19', str(limit)], check=True,
                     capture_output=True, text=True).stdout
    result = {}
    for row in output.splitlines():
        a, d, exponent, *_ = map(int, row.split())
        result[a,d] = F(exponent,4)
    if result.keys() != {(a,d) for a in range(19,limit+1) for d in range(1,a+1)}:
        raise AssertionError('Incomplete rank table')
    return result


def compare(limit):
    ranks = rank_table(limit)
    absolute = []
    relative = 0
    for a in range(limit+1):
        for d in range(a+1):
            D = F(d*(d+1),2)
            w = a-d
            # The three quotients of odd order act on the full Sylow subgroup.
            normal = F(12*d,5)+2
            pure = min(F(a*d*w,2),ranks.get((a,d),F(a*d*w,2)))
            for direct in (True,False):
                absolute_weight=normal if direct else marked(a,d,False)
                relative_weight=normal+d*d if direct else marked(a,d,True)
                gap=4*(D-2*w-4)-relative_weight
                if D>=2*w+4 and gap>=18:
                    relative+=1
                else:
                    absolute.append((upper_int(BITS*(pure+absolute_weight)),a,d,direct))
    if F(relative,2**18)+F(1,128) >= F(1,32):
        raise AssertionError('The relative and absolute allowances exceed 1/32')
    gaps = []
    for m in range(58,limit+5):
        upper = summed([exponent for exponent,a,_,_ in absolute if a+4<=m])
        gap = higman(m)-F(upper,BITS)
        if gap <= 7:
            raise AssertionError(f'The absolute bound exceeds its allowance at m={m}')
        gaps.append((gap,m))
    print('Relative profiles',relative)
    print('Least absolute gap and exponent',*min(gaps))


if __name__ == '__main__':
    compare(105)
