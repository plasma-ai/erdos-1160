"""Compare ten mixed orders below 16384 using bounded quotients."""

from math import log2, prod

from horn_counts import horn_counts
from cohomology_12288 import gl, kernel_count, prime_part, RANK_COUNTS_1024


ROWS = horn_counts()


def known(order):
    pieces = ROWS[order - 1][:2]
    assert min(pieces) >= 0
    return sum(pieces)


def count_by_rank(exponent, rank):
    if exponent >= 11:
        return kernel_count(exponent,rank)
    if exponent == 10:
        return RANK_COUNTS_1024[rank-1]
    if rank == exponent:
        return 1
    if rank == exponent-1:
        return min(known(2**exponent), (rank//2 + 1)*2**rank)
    return known(2**exponent)


def actions(rank, factors):
    return prod(prime_part(gl(rank),p)**a for p,a in factors)


def head(two, factors, auto, copies):
    return copies*sum(count_by_rank(two,rank)*(actions(rank,factors)+auto**rank)
                      for rank in range(1,two+1))


def nontrivial(exponent, factors, moving_min, generators, relations):
    bound = 0
    for rank in range(moving_min,exponent+1):
        best = 0
        for moving in range(moving_min,rank+1):
            fixed = rank-moving
            centralizer = fixed**2 + moving**2//moving_min
            centralizer += (fixed+moving//moving_min)*(exponent-rank)
            best = max(best, generators*centralizer + relations*(exponent-moving))
        bound += count_by_rank(exponent,rank)*actions(rank,factors)*2**best
    return bound


def ordinary(two, factors, moving_min, auto, copies, generator_cap):
    bound = head(two,factors,auto,copies)
    for j in range(1, min(two,auto.bit_length()-1)+1):
        generators = min(j,generator_cap)
        relations = j*(j + 1)//2
        bound += copies*auto**generators * nontrivial(two-j,factors,moving_min,generators,relations)
    return bound


def mixed_bounds():
    bounds = {
        9216: ordinary(10,((3,2),),2,16,2,2),
        10240: ordinary(11,((5,1),),4,4,1,2),
        10752: ordinary(9,((3,1),(7,1)),2,4,1,2),
        11264: ordinary(10,((11,1),),10,2,1,1),
        11520: ordinary(8,((3,2),(5,1)),2,64,2,3),
        12800: ordinary(9,((5,2),),4,32,2,5),
        13312: ordinary(10,((13,1),),12,4,1,2),
        13824: ordinary(9,((3,3),),2,32,5,5),
        14336: ordinary(11,((7,1),),3,2,1,1),
        15360: ordinary(10,((3,1),(5,1)),2,8,1,2),
    }
    for order,nonsolvable in ((10752,5133),(11520,39585)):
        assert ROWS[order-1][0] == nonsolvable
        bounds[order] += nonsolvable

    # The odd Fitting subgroup of the coset image has order 7.
    # For j=0, count a possibly noncyclic complement C7:C3 on the normal Sylow 2-subgroup.
    bounds[10752] += sum(count_by_rank(9,d)*actions(d,((7,1),))*2**(9*d)
                         for d in range(1,10))
    # For j=1, the quotient is C7:C6 with its faithful action.
    bounds[10752] += nontrivial(8,((7,1),),3,1,1)
    bounds[10752] += known(1536)*6**10

    # The exceptional coset images with Fitting subgroup C3^2 are the same
    # as at order 6912. The kernel has order 2^6 or 2^5 here.
    bounds[13824] += nontrivial(6,((3,2),),2,2,12)
    bounds[13824] += nontrivial(5,((3,2),),2,3,18)
    bounds[13824] += known(1536)*48**10*9

    # Nonsolvable groups have 2-group radical and quotient A5 or S5.
    bounds[15360] += sum(count_by_rank(8,d)*actions(d,((3,1),))*2**(8*(d+2))
                         for d in range(1,9))
    bounds[15360] += sum(count_by_rank(7,d)*actions(d,((5,1),))*2**(7*(d+4))
                         for d in range(1,8))

    return bounds


def main():
    for order,bound in sorted(mixed_bounds().items()):
        print(order,bound,round(log2(bound),4))
        assert bound < 2**122


if __name__ == '__main__':
    main()
