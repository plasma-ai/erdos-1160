# Ranks twelve and thirteen at order $3\cdot2^{27}$

The exact upper bounds for the normal Sylow contributions have base-two
logarithms $1422.700724$ at rank twelve and $1428.320031$ at rank thirteen.
Their sum is less than $2^{-14}$ of the Higman lower bound for $g(2^{29})$
with parameters $(19,10)$. The weight per rank-$d$ kernel is
$2^d+|\operatorname{GL}(d,2)|_3$. [Integer computation](normal_rank_thirteen_m29.py)

Use the central quotient recurrence with target kernel order $2^{27}$
and base order $2^{d+10}$. Write $k=\log_2|P'|$, $c=\operatorname{cl}(P)$,
$f=d(P'/\gamma_3(P))$, and $s=n-d-k$ for a kernel of order $2^n$.
At $s\le1$ the derived layers are elementary, and the recurrence
groups central lifts within each layer. It uses the largest class-three
quotient at or above the base order as a direct seed. The seed counts
with elementary abelianization improve for third-layer width one or
two and for $(k,c,f)=(10,3,5)$. [Previous recurrence](normal_rank_thirteen_m28.md) · [Narrow third layer](narrow_third_layer_m29.md) · [First rank five](normalized_class_three_m29.md)

At $s\ge2$, take the smaller of the previous single central lift bound
and the whole-layer extension count that includes all allowed abelian
coefficient types. At the base order, the class-four profile
$(s,k,c,f)=(2,8,4,2)$ has its own count. [Grouped lifts](grouped_larger_excess_m29.md) · [Class-four seed](class_four_excess_two_m29.md)

## Class-two base profiles with larger excess

Write $A=P/P'$ and $K=P'$ for a class-two profile. The bracket surjects
from $\bigwedge^2 A$ onto $K$. For each abelianization type with rank $d$
and order $2^{d+s}$, list the logarithms of the cyclic factors of
$\bigwedge^2 A$ by taking pairwise minima of the corresponding
logarithms for $A$. A possible $K$ of rank $f$ must have its cyclic
factor logarithms bounded componentwise by the largest $f$ entries
in this list. This follows from the surjections on the elementary
layers for multiplication by two. It rules out the two largest
remaining ordinary rank-thirteen profiles $(k,c,f)=(8,2,4)$ and
$(6,2,2)$.

If $K$ is elementary, its transgression is injective and gives an
$f$-space in $H^2(A,\mathbb F_2)$, whose dimension is $\binom{d+1}{2}$. Count
extensions up to change of basis of $K$ by a Gaussian coefficient.
If $K$ is not elementary, the universal coefficient sequence makes
$\log_2|H^2(A,K)|$ the sum of the pairwise minima between the
cyclic factor logarithms of $K$ and those of $A$ and $\bigwedge^2 A$.
Sum these bounds over the possible abelian group types. Use this count
when it improves on the refined Frattini-1024 total. [Cyclic-type calculations](larger_excess_seed_m27.md)

Run from the directory containing this file.

~~~sh
python3 -B normal_rank_thirteen_m29.py
~~~
