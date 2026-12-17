"""Screen finite dyadic intervals with logarithmic odd-part shells."""

from fractions import Fraction as F
from pathlib import Path


def higman(m):
    return F(2,27)*m**3-F(4,9)*m*m+F(2,9)*m-2


def shell_bound(a, b, kernel_bound):
    """Return an exponent valid for each odd h in (2^(b-1), 2^b)."""
    rho = F(84,53)
    x = a+b
    full = (a**3+b**3/rho**2)/8 + F(a*a,2) + a*b + b*b/(2*rho) + F(9*x,2)
    marked = kernel_bound + a*a+a*b+F(3,5)*b**3+4*b*b+14*b
    return min(full, marked)


def kernel_bounds():
    path = Path(__file__).with_name("unweighted_finite_kernels.tsv")
    bounds = {}
    for line in path.read_text().splitlines():
        fields = line.split()
        if len(fields) != 7:
            continue
        n, value = map(int, fields[:2])
        bounds[n] = F(value, 4)
    return bounds


def small_even_high_shell(m, a):
    # Bound the cumulative contribution across all e=v_3(h) separately.
    mantissa = (3**1024).bit_length()-1
    lower = F(mantissa, 1024)
    upper = lower + F(1, 1024)
    min_other_prime = F(58,25)
    assert 5**25 > 2**58
    interval_end = m-a
    terms = []
    for e in range(int(interval_end/lower)+1):
        U = e*upper
        V = interval_end-e*lower
        if V < min_other_prime:
            V = F(0)
        X = a+U+V
        cubic = F(a**3,8)+F(e**3,8)*upper+V**3/(8*min_other_prime**2)
        quadratic = F(a*a,2)+a*(U+V)+F(e*e,2)*upper+e*V+V*V/(2*min_other_prime)
        ranks = a.bit_length()+max(1,e).bit_length()+V/min_other_prime
        terms.append(cubic + quadratic + F(7,2)*X + ranks + V)
    return max(terms) + len(terms).bit_length()


def main():
    bounds = kernel_bounds()
    maximum = min(331, max(bounds))
    at_size = {m: [] for m in range(maximum+1)}
    for a in range(1, maximum - 1):
        elementary = F(a**3, 8) + a.bit_length()
        pure = min(bounds.get(a, elementary), elementary)
        for b in range(2, maximum-a+1):
            at_size[a+b].append((shell_bound(a,b,pure), a,b))
    unresolved = {}
    cumulative = {}
    active = []
    for m in range(3, maximum + 1):
        active.extend(at_size[m])
        if m < 25:
            continue
        target = higman(m)
        margin = 2 * m.bit_length() + 2
        unresolved[m] = max((b for exponent, a, b in active if exponent >= target), default=1)
        cumulative[m] = max((b for exponent, a, b in active
                             if exponent + b + margin >= target), default=1)

    for m in range(26, 35):
        margin = 2*m.bit_length()+3
        target = higman(m)
        assert small_even_high_shell(m,2) < target-4, (m,small_even_high_shell(m,2)-target)
        k = m-1
        if k <= 26:
            d = (2*k+1)//3
            w = k-d
            exact_higman_exponent_cap = (d*(d+1)//2)*w-d*d-w*w+4
            assert exact_higman_exponent_cap <= higman(k)+9
        assert higman(k)+10+F(8*k,5) < target-4
        others = [exponent+b for size in range(m+1) for exponent,a,b in at_size[size]
                  if a >= 3 and b >= 15]
        assert not others or max(others)+margin < target, (m, max(others)+margin-target)
    print("High odd parts h>2^14 have cumulative count less than g(2^m)/4 from m=26.")

    for label, table in (("Pointwise", unresolved), ("Cumulative", cumulative)):
        print(label)
        print("Largest unresolved shell after 34",
              max((floor, m) for m, floor in table.items() if m >= 35))
        for b in (5, 6, 7, 8, 9, 15):
            print("Largest m with an unresolved shell at least", b,
                  max((m for m, floor in table.items() if floor >= b), default=0))

    assert maximum == 331
    assert all(cumulative[m] <= 14 for m in range(35,332))



if __name__ == "__main__":
    main()
