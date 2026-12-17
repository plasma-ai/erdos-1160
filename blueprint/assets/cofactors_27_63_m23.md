# Solvable groups with odd parts 27 and 63 at m=23

The [integer computation](cofactors_27_63_m23.py) bounds the number of solvable
groups of order $27\cdot 2^{18}$ by $2^{659}$ and of order
$63\cdot 2^{17}$ by $2^{653}$. The sum of the two bounds, multiplied by
$2^{16}$, is still below the Higman lower bound for $g(2^{23})$ with quotient
dimension fifteen and central Frattini dimension eight. Burnside's two-prime
theorem implies that all groups of order $27\cdot 2^{18}$ are solvable.

## Odd part 27

Use the [odd Fitting subgroup argument](cofactors_5_9_27.md)
with Sylow exponent eighteen. In the proper Fitting case with trivial
kernel action, the quotient by the order-nine Fitting subgroup has order
$3\cdot2^{18}=786432$. Use its [dedicated upper bound](order_786432.py).

In the full Fitting case, let $A$ be the Fitting subgroup of the Sylow
coset image, and let $T$ be its complement. Refine the term where $T$ has
order sixteen and Frattini rank three. Then $\Phi(T)$ has order two,
each square in $T$ lies in $\Phi(T)$, and each fourth power is trivial.

Write $K$ for the kernel of the Sylow coset action, with $|K|=2^k$, and
$V=K/\Phi(K)$. The lifts of the marked generators of $T$ normalize the
chosen copy of $A$. Their fourth powers lie in $K$, so their linear
actions on $V^A$ have fourth power the identity. For $f=\dim V^A$, the
[Jordan-block count](odd_cofactor_262144.py)
uses only blocks of size at most four. Denote this count by $U(f)$.

If the moving part of $V$ has dimension $t\ge2$, multiply the fixed-space
count by the earlier upper bound for all moving intertwiners. This also
bounds the subset satisfying the action and relator constraints. The
earlier normalizer estimate for the three generator lifts and nine
relator values then gives
$$
U(f)^3\,
2^{3(\lfloor t^2/2\rfloor+(f+\lfloor t/2\rfloor)(k-f-t))+9(k-t)}.
$$
Take the maximum over $2\le t\le\dim V$, multiply by the rank-specific
kernel bounds and the odd-action bounds, and sum over the ranks.

## Odd part 63

Use the [m=22 presentation bounds](cofactors_27_63_m22.md)
with Sylow exponent seventeen. The proper Fitting quotient of order twelve
uses two generators and three relators. In the full Fitting case the
quotients of orders sixteen and thirty-two use three generators and
nine and twelve relators, respectively.

Run from the directory containing this file.

```sh
  python3 -B cofactors_27_63_m23.py
```
