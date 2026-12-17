# Cumulative group counts for odd parts five and seven

For every integer $28\le m\le65$, groups of order below $2^m$ with odd
part five or seven together number less than $H_m/512$, where $H_m$
is the largest Higman class-two lower bound for $g(2^m)$.

## The fixed-kernel action counts

For a group of order $q\cdot2^a$ with a normal Sylow subgroup, count
above each Sylow 2-subgroup of rank $d$. The two weights are
$|\operatorname{Aut}(C_q)|_2^d$ and $|\operatorname{GL}(d,2)|_q$.
If neither Sylow subgroup is normal, use $P=O_2(G)$ of order $2^n$ and
rank $d$, where $n=a-j$ and $G/P=C_q\rtimes C_{2^j}$ with faithful
action. There is one such quotient per allowed $j$, because the units
modulo $q$ have a unique subgroup of each order. Fix its generator
action and choose the marked lifts as in the
[small-prime action comparison](small_prime_cofactor_action_weights.md).

Let $\alpha$ and $\beta$ be the actions of the odd and even lifts on
$P/\Phi(P)$. On the $f$-dimensional fixed space of $\alpha$, the map
$\beta$ has the form $I+N$ with $N^{2^j}=0$. The power of the marked even
lift projects to $\ker N$ in this fixed space. For each possible Jordan
partition with $c_i$ blocks of size $i\le2^j$, multiply the number of
maps of that Jordan type by $2^{\sum_i c_i}$. The number of maps is
$|\operatorname{GL}(f,2)|$ divided by the centralizer order

$$2^{\sum_k(\sum_{i\ge k}c_i)^2-\sum_i c_i^2}
\prod_i |\operatorname{GL}(c_i,2)|.$$

This is the automorphism order of the direct sum of the modules
$\mathbb F_2[t]/t^i$ in the given multiplicities. Its endomorphism
algebra has dimension $\sum_k(\sum_{i\ge k}c_i)^2$ and semisimple
quotient $\prod_i\operatorname{Mat}_{c_i}(\mathbb F_2)$.

On the nontrivial blocks use the exact factor
$|\operatorname{GL}(s,16)|/|\operatorname{GL}(s,2^{4/2^j})|$
when $q=5$, and $|\operatorname{GL}(s,8)|$ when $q=7$. The first is
the finite-field descent count. In the second case the two cubic
types are exchanged, so one intertwiner determines the other. The
number of module generators is $f+s$ or $f+2s$, respectively. Lifting
the conjugation and the marked power therefore costs at most
$2^{(f+s+1)(n-d)}$ or $2^{(f+2s+1)(n-d)}$, since the fixed-space power
choices were counted in the Jordan sum. Maximize over the moving
multiplicity $s\ge1$ and multiply by $|\operatorname{GL}(d,2)|_q$ for
the possible odd action.

## The kernel ranks and the exact comparison

Use the same [two rank generators](cofactor_27_middle.md) and elementary
upper bound as for odd part 27. At exponents 23 through 27 include the
previous exact normal Sylow rank estimates for odd part three. At
exponents 28 through 38 include its [ranks one through nine](normal_low_ranks_30_to_52.md)
and the [central quotient recurrence](normal_rank_thirteen_m29.md) for
ranks ten through thirteen. The recurrence uses the same seeds at order
$2^{d+10}$, the same cohomology constraints at each central quotient,
and the full range of layer widths to the new terminal exponent.
[Grouped central lifts](grouped_larger_excess_m29.md)

The normal Sylow rank estimates count the pure kernel bound times
the exact multiplier $2^d+|\operatorname{GL}(d,2)|_3$. Divide the integer
estimate by that multiplier before reusing it, checking each remainder.
For each $m$, the [program](prime_five_seven_middle.py) adds the prime-order
groups and all orders $q\cdot2^a$ with $1\le a\le m-3$, then compares
the sum by integer multiplication.
