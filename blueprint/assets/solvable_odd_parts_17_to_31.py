"""Compare the solvable odd parts 17 through 31 using fixed quotient bounds."""

from fractions import Fraction as F

from middle_solvable_rank_split import BITS, higman, kernel_bounds, summed, upper_int

ODD_FACTORS = (
    (17, ((17, 1),)), (19, ((19, 1),)), (21, ((3, 1), (7, 1))),
    (23, ((23, 1),)), (25, ((5, 2),)), (27, ((3, 3),)),
    (29, ((29, 1),)), (31, ((31, 1),)),
)


def two_valuation(n):
    return (n & -n).bit_length()-1


def quotient_upper(j, factors, log_weights):
    exponents = [j, *(e for _,e in factors)]
    weights = [F(1), *log_weights]
    per_prime = sum((F(e**3,8)+F(e*e,2)+F(7*e,2))*weight
                    for e,weight in zip(exponents,weights))
    pairs = sum(e*f*weight for k,e in enumerate(exponents)
                for f,weight in zip(exponents[k+1:],weights[k+1:]))
    ranks = sum((e-1).bit_length() for e in exponents if e > 0)
    return per_prime+pairs+ranks


def fixed_upper(a, factors, pure):
    weights = [F((p**256).bit_length(),256) for p,_ in factors]
    B = sum(weight*e for weight,(_,e) in zip(weights,factors))
    limit = sum(two_valuation(p**i-1) for p,e in factors for i in range(1,e+1))
    maxima = []
    for j in range(min(a,limit)+1):
        n = a-j
        quotient = upper_int(BITS*quotient_upper(j,factors,weights))
        mark_const = pure[a]+BITS*j*a
        kernel_const = BITS*n*j*(j+1)//2
        common_coeff = upper_int(BITS*(n+B))
        kernel_coeff = BITS*n*j+common_coeff
        if factors == ((3,3),):
            quotient_rank = min(3,j)
            relators = quotient_rank*(2*j+1-quotient_rank)//2
            kernel_const = BITS*n*relators
            kernel_coeff = BITS*n*quotient_rank+upper_int(BITS*F(18,5))
        if factors == ((5,2),):
            quotient_rank = (0,1,2,2,3,2)[j]
            relators = quotient_rank*(2*j+1-quotient_rank)//2
            kernel_const = BITS*n*relators
            kernel_coeff = BITS*(n*quotient_rank+2)
            quotient = min(quotient, BITS*(0 if j==5 else 1+5*quotient_rank))
        bounds = [min(mark_const+common_coeff*d,
                      kernel_const+kernel_coeff*d+min(pure[n],BITS*n*d*(n-d)//2))
                  for d in range(n+1)]
        maxima.append(summed(bounds)+quotient)
    bound = summed(maxima)
    if len(factors)==1 and factors[0][1]==1:
        normal = pure[a]+upper_int(BITS*(a*B+1))
        general = [normal]
        for j in range(1,min(a,limit)+1):
            n=a-j
            general.append(pure[n]+BITS*(n*n+3*n))
        bound=min(bound,summed(general))
    return bound


def main():
    bounds = kernel_bounds()
    pure = []
    for n in range(332):
        elementary = F(n**3,8)+n.bit_length()
        pure.append(upper_int(BITS*min(bounds.get(n,elementary),elementary)))
    active = []
    least_gap = None
    for m in range(101,332):
        lower = 1 if m == 101 else m-5
        for a in range(lower,m-4):
            for _, factors in ODD_FACTORS:
                active.append(fixed_upper(a,factors,pure))
        upper = summed(active)
        gap = higman(m)-4-F(upper,BITS)
        assert gap > 0, (m,gap)
        least_gap = gap if least_gap is None else min(least_gap,gap)
    assert least_gap > 31
    print('Solvable odd parts 17 through 31 are below g(2^m)/16 from m=101 through 331.')
    print('Least exponent gap after summation', least_gap)


if __name__ == '__main__':
    main()
