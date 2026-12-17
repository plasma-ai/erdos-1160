# Rank-nine normal Sylow contribution at order 50331648

The [integer computation](normal_rank_nine_m26.py) bounds groups of order
$3\cdot2^{24}$ with a normal Sylow subgroup and Sylow 2-subgroup of
rank nine. The contribution is below one two hundred fifty-sixth of
the Higman lower bound for $g(2^{26})$ with parameters $(17,9)$.

Use the rank-nine central-lift recurrence, with the refined order-$2^{19}$
seed count and the minimum of the cohomology exponents used in the
exponent-25 comparison. The profile $(n,k,c,f)$ records the logarithm
of the order, the logarithm of the derived order, the nilpotency class,
and the rank of the first commutator layer. Starting from the target,
stop at order $2^{19}$, an abelian quotient, or an earlier class-three
profile with abelianization of order at most $2^{10}$. As in the
rank-nine recurrence, a class-three target itself can also be reached
from an earlier profile. Use the existing Gaussian counts for the
class-three stopping profiles except for $(19,10,3,4)$.

The class-three exceptional count for $(19,10,3,4)$ uses the method
from the rank-ten case at order $2^{22}$. The Frattini subgroup equals
the derived subgroup and is abelian of exponent at most four. Use the
known exponent-four Frattini counts for its nonelementary types. For
the elementary type, the action differences map its quotient by
$\gamma_3$ to $\gamma_3$, so they are maps from a four-dimensional
space to a six-dimensional space. Count their action images with the
ordered basis bound, and use the cohomology estimate according to
the maximum rank of any difference in the image.

Among the profiles ordinarily counted at order $2^{19}$, separate
$(19,8,4,1)$ and $(19,10,4,4)$. The remaining ordinary profiles have
maximum lift cost $535$. The profile $(19,8,4,1)$ uses the same direct
cyclic-first-layer count as the rank-ten case at exponent 25. The
abelianization has two possible types. The cyclic second layer has
order $2^b$ with $1\le b\le2$. The Jacobi identity bounds the order
of the third layer by $2^{2b}$, and the logarithmic orders of the
second, third and fourth layers sum to eight. Count the cyclic
second layer using cohomology of the abelianization. Count the two
remaining central extensions using their quotient profiles and the
cohomology bound for arbitrary central coefficients.

## Counting lifts by lower central layer

For the seed $(19,10,4,4)$ use the full refined seed count. Its
abelianization is elementary abelian, so all higher lower central
layers are elementary abelian. More generally, this holds when the
abelianization has just one cyclic factor of order four and all others
have order two, by multilinearity of simple brackets. Use the
quotient chain which repeatedly removes a central subgroup of order
two from the last nonzero lower central term. In the lifting direction,
group the steps into maximal runs whose child groups have the same
class $j$. The class of the seed of the first run may be $j$ or $j-1$.
After that, each successive run has class one higher than the preceding
run, because a lift changes class by at most one.

A run of width $u$ gives one central extension with kernel of order
$2^u$ in $\gamma_j$ of the ending group. Indeed, lower central terms
surject onto the corresponding terms of each quotient. Iterating this
fact shows that the kernel of the composite quotient stays within
the same lower central term. This term is central and elementary
abelian in the ending group. If the starting quotient has second
cohomology dimension at most $h$, the run gives at most
${h\brack u}_2$ groups over it. Transgression is injective since the
kernel lies in the derived subgroup, so the Gaussian factor counts
subspaces up to change of basis in the kernel.

The [block recurrence](normal_elementary_lifts_m26.py) sums these
products over the widths and classes of successive runs. The
first commutator rank is unchanged when the child class is at least
three, since the kernel lies in $\gamma_3$. When the child has class
two, its first commutator rank is the rank of its elementary derived
subgroup. The computation uses this block count only for the class-four
seed, whose descendants cannot return to a class-three stopping
profile.

Finally multiply the sum by the normal Sylow factor
$2^9+|\operatorname{GL}(9,2)|_3=755$.

~~~sh
python3 -B normal_rank_nine_m26.py
~~~
