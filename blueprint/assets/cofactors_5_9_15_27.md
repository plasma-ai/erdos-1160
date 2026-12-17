# Odd cofactors 5, 9, 15, and 27 at m=20

The [integer computation](cofactors_5_9_15_27.py) verifies the following
orders against the Higman lower bound for $g(1048576)$.

- For $655360=5\cdot 2^{17}$ use the order-327680 Sylow coset
  argument with Sylow exponent seventeen. In the quotient
  $C_5\rtimes T$, where $T$ has order two or four, each rank of
  the 2-group kernel uses the same linear fixed-space estimate.
- For $589824=9\cdot 2^{16}$ and $983040=15\cdot2^{16}$ use the
  order-262144 odd-cofactor argument with $b=16$. The nonsolvable
  groups at 983040 have quotient by the solvable radical $A_5$
  or $S_5$, as at order 491520. The only simple order dividing
  983040 is 60, and two copies cannot occur. Apply the same
  marked generators and presentation counts, doubling the radical
  orders. All groups at 589824 and 655360 are solvable by Burnside.
  [Breuer's simple-order table](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/views/simplebyorder.html)

## Order 884736

The order is $27\cdot2^{15}$, so all groups are solvable.
Use the earlier order-442368 Fitting subgroup split, with
$b=15$ and the known bound at order 98304 for the trivial action
on the proper Fitting branch. Keep the refined two-generator
presentation of $\mathrm{GL}(2,3)$ in the nontrivial proper-Fitting
branch.

For the full Fitting branch, refine the term where $|T|=8$.
If $T$ needs at most two generators, its polycyclic presentation
can be converted to at most five relators on the two generators,
by the same formula used in the earlier count. Count these
subgroups of the fixed automorphism Sylow group by two
generator choices, each with at most 32 possibilities.

Otherwise $T=C_2^3$. Each of its three generators has order two.
As in the earlier extension count, choose a lift in the normalizer
of the chosen odd Hall complement $A$, projecting to the selected
generator of $T\le\Gamma$. The square of this lift belongs to the
2-group kernel $P$, hence acts trivially on $V=P/\Phi(P)$.
Thus the conjugation action on $V^A$ of dimension $f$ is an
involution or the identity. The exact number of choices is
the cyclic Jordan count $U(f)$ already used for odd cofactors
nine and fifteen.

For the complementary $A$-module of dimension $t\ge2$, the
intertwiner count on each generator is still at most
$2^{\lfloor t^2/2\rfloor}$. Use the earlier lift count on the
fixed and moving components together. With $d=f+t$, $|P|=2^k$,
the three lifts and the six relation values contribute at most
$$
U(f)^3\,
2^{3(\lfloor t^2/2\rfloor+(f+\lfloor t/2\rfloor)(k-d))+6(k-t)}.
$$
Maximize over $2\le t\le d$, multiply by the earlier counts of
kernels and actions of $A$, and sum over the ranks $d$. Retain
the factor $5\cdot32^3$ for the odd groups and possible images
of $T$ in their automorphism groups.

The computation uses exact integer arithmetic and compares each
total bound to Higman's lower bound by cross multiplication.

```sh
```
