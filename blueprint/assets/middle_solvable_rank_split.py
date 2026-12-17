"""Exact marked-Sylow and high-rank-kernel shell comparison."""

from fractions import Fraction as F

from middle_solvable_shells import higman, kernel_bounds, shell_bound, small_even_high_shell

BITS = 16
GRID = 32


def upper_int(x):
    return -((-x.numerator)//x.denominator)


def mantissas():
    result = []
    for r in range(BITS):
        target = 1 << (GRID*BITS+r)
        lower = 1 << GRID
        upper = 2*lower
        while upper-lower > 1:
            middle = (lower+upper)//2
            if middle**BITS >= target:
                upper = middle
            else:
                lower = middle
        result.append((1 << GRID) if r == 0 else upper)
    return result


MANTISSAS = mantissas()


def summed(exponents):
    """Return a verified exponent on the 1/BITS grid for the sum."""
    high = max(exponents)
    units = 0
    for exponent in exponents:
        whole, fraction = divmod(exponent-high, BITS)
        shift = -whole
        if shift > GRID+1:
            units += 1
        else:
            units += (MANTISSAS[fraction]+(1 << shift)-1) >> shift
    return high + (units**BITS-1).bit_length() - GRID*BITS


def compare(bounds):
    def pure_count(n):
        elementary = F(n**3,8)+n.bit_length()
        return upper_int(BITS*min(elementary,bounds.get(n,elementary)))

    pure = [pure_count(n) for n in range(332)]
    rho = F(84,53)
    at_size = {m: [] for m in range(332)}
    for a in range(1,330):
        for b in range(2,332-a):
            baseline = upper_int(BITS*shell_bound(a,b,F(pure[a],BITS)))
            if b > 14:
                at_size[a+b].append((baseline,a,b))
                continue
            quotient_fixed = b**3/(8*rho**2)+b*b/(2*rho)+F(9*b,2)
            maxima = []
            for j in range(min(8*b//5,a)+1):
                n = a-j
                quotient = upper_int(BITS*(quotient_fixed+F(j**3,8)+F(j*j,2)+j*b+F(9*j,2)))
                mark_const = pure[a]+BITS*j*a
                kernel_const = BITS*n*j*(j+1)//2
                mark_coeff = BITS*(n+b)
                kernel_coeff = BITS*(n*(j+1)+b)
                ceiling = [min(mark_const+mark_coeff*d,
                               kernel_const+kernel_coeff*d+min(pure[n],BITS*n*d*(n-d)//2))
                           for d in range(n+1)]
                maxima.append(summed(ceiling)+quotient)
            at_size[a+b].append((min(baseline,summed(maxima)),a,b))

    active = [[] for _ in range(332)]
    remaining = {}
    for m in range(1,332):
        for exponent,a,b in at_size[m]:
            active[b].append((exponent+BITS*(b-2),a))
        if m < 26:
            continue
        shell_sums = {}
        for b in range(2,m):
            terms = [exponent for exponent,a in active[b]
                     if m > 34 or a >= 3 or b < 14]
            if terms:
                shell_sums[b] = summed(terms)
        if m <= 34:
            k = m-1
            small_even = small_even_high_shell(m,2)
            small_odd = higman(k)+10+F(8*k,5)
            shell_sums[m] = summed([upper_int(BITS*small_even), upper_int(BITS*small_odd)])
        threshold = BITS*(higman(m)-2)
        suffix = []
        for b in range(m,1,-1):
            if b in shell_sums:
                suffix.append(shell_sums[b])
            if suffix and summed(suffix) >= threshold:
                remaining[m] = b
                break
        else:
            remaining[m] = 1

    expected = {5:109, 6:91, 7:75, 8:60, 9:51, 10:48, 11:45, 12:25, 13:25, 14:25}
    for b in expected:
        last = max((m for m,t in remaining.items() if t>=b), default=25)
        print(f'High shell b≥{b}: last failure {last}')
        assert last <= expected[b]
    assert all(remaining[m] <= 11 for m in range(26,332))
    assert all(remaining[m] <= 4 for m in range(110,332))
    return remaining


def main():
    compare(kernel_bounds())


if __name__ == "__main__":
    main()
