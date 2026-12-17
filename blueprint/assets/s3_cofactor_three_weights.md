# Extension counts at odd cofactor three with neither Sylow subgroup normal

Let $G$ have order $6\cdot2^n$ with neither Sylow subgroup normal.
Its action on the three Sylow 2-subgroups has transitive image
$S_3$ and kernel $P=O_2(G)$ of order $2^n$. The number of such
groups over a fixed kernel of Frattini rank $d$ and corank $w=n-d$
is at most $2^{d^2/2+dw+13}$. When $d\ge2w+5$, a second
comparison bounds the total of these groups of orders below
$2^m$ by $g(2^m)/63$.

## Fixed-kernel weights

In the preimage of the normal $C_3$ in the quotient, choose a
complement $\langle c\rangle$ to $P$ by Schur–Zassenhaus.
Conjugacy of these complements allows a transposition lift $s$
that satisfies $scs^{-1}=c^{-1}$. Its action $\beta$, the action
$\alpha$ of $c$, and $y=s^2\in P$ determine the extension by
the resulting presentation. The relations reduce every word to
one of at most $6|P|$ forms, and the given group realizes that
order. The element $y$ is fixed by both $\alpha$ and $\beta$.

On $V=P/\Phi(P)$, let $2a$ be the moving dimension of $\alpha$,
and $f=d-2a$ its fixed dimension. Then $a\ge1$. A trivial
linear action would force $\alpha=1$, since the kernel of the
automorphism action on $V$ is a 2-group. This would make
$\langle c\rangle$ normal. The involution induced by $\beta$
has rank $j$ after subtraction of the identity on the fixed
block. Its action on the moving block is semilinear over
$\mathbb F_4$ for the nontrivial automorphism. Such an involution
has a basis of fixed vectors over $\mathbb F_4$. Indeed for $v$
and a primitive cube root $\omega$, the two fixed vectors
$v+\beta v$ and $\omega v+\omega^2\beta v$ span $v$ over that
field. The conjugacy class on the whole of $V$ is therefore
determined by $(a,j)$.

For each fixed $\alpha$, there are at most
$4\cdot2^{a^2}$ semilinear involutions on the moving block,
by the quotient $|\operatorname{GL}(a,4)|/|\operatorname{GL}(a,2)|$.
On the fixed block the exact number with rank $j$ is
${f\brack j}_2{f-j\brack j}_2|\operatorname{GL}(j,2)|$.
Choose the image and kernel of the square-zero difference, then
the isomorphism from the quotient by the kernel to the image.
The Gaussian bound gives at most $16\cdot2^{2j(f-j)}$ choices.
With the linear pair fixed, the lifts of $\beta$ satisfying
the inversion relation differ by a Frattini-kernel automorphism
commuting with $\alpha$. Its values on lifts of $f+a$ module
generators determine it, giving at most $2^{(f+a)w}$ choices.
There are at most $2^{f-j+w}$ possibilities for $y$.

Up to conjugacy in $\operatorname{Aut}(P)$, the choices of
$\alpha$ are bounded by $|\operatorname{GL}(d,2)|_3$. The kernel
on $V$ is a 2-group, so a Sylow 3-subgroup injects into the
linear group. The valuation calculation gives
$|\operatorname{GL}(d,2)|_3\le2^{6d/5}$.
[Order-three actions](order_three_sylow_action.md)

Thus each $(a,j)$ term is at most
$$64\,|\operatorname{GL}(d,2)|_3\,2^{a^2+2j(f-j)-j+(f+a+1)w+f}.$$
Completing a square gives $2j(f-j)-j\le f^2/2-f/2+1/8$.
After substituting $f=d-2a$, the remaining expression is convex
in $a$. Its maximum on $1\le a\le d/2$ is at $a=1$ for $d\ge4$,
as comparison with the other endpoint shows. For $d=2,3$ the
sole admissible integer is $a=1$. This bounds the exponent in
the term by $d^2/2+dw-3d/2+17/8$. There are at most $(d+1)^2$
terms, and $(d+1)^2\le2^{4+3d/10}$ for $d\ge2$. The latter
inequality holds for $2\le d\le9$ by raising to the tenth power.
After that, the ratio of successive squares is below $2^{3/10}$.
Multiplying the bounds gives the stated fixed-kernel weight.

## Relative comparison at high rank

Let $A$ be the automorphism image on $V$. Each ambient linear
conjugacy class determined by $(a,j)$ splits into at most
$[\operatorname{GL}(d,2):A]$ orbits under $A$. An order-three
linear action has at most one lift up to conjugacy by the
Frattini kernel, by Schur–Zassenhaus in the inverse image
of its cyclic subgroup. For each marked pair the remaining
cost is at most $2^{(f+a)w+f-j+w}$ as above. Summing over
$a\ge1,j\ge0$ costs less than four times the $a=1,j=0$ term,
since the two geometric ratios are $2^{-(w+2)}$ and $1/2$.
Thus a second upper weight for each kernel is
$$[\operatorname{GL}(d,2):A]\times 4\cdot2^{dw+d-2}.$$

Write $D=d(d+1)/2$, $w_0=\dim(\Phi(P)/P_3)$ with
$P_3=\Phi(P)^2[\Phi(P),P]$, and
$z=\dim (Z(P)\cap\Phi(P))[2]$. The
[Frattini extension comparison](frattini_extension_comparison.md)
with three central dimensions assigns weight at least
$2^{3(D-w_0-z-3)}/|A|$ to groups of order $2^{n+3}$ and
rank $d$ when $D\ge w_0+z+3$. This inequality holds when
$d\ge2w+5$ since $w_0,z\le w$. Using
$|\operatorname{GL}(d,2)|\le2^{d^2}$, the ratio of the upper
action weight to the lower target weight satisfies
$$
\frac{[\operatorname{GL}(d,2):A]\times 4\cdot2^{dw+d-2}}
     {2^{3(D-w_0-z-3)}/|A|}
\le 2^{d^2+dw+d-3(D-w_0-z-3)}
=2^{dw-D+3w_0+3z+9}
\le 2^{dw-D+6w+9}.
$$
The final inequality uses $w_0+z\le2w$. At $d=2w+5$ the
last exponent equals $-6$. At fixed $w$ it
decreases by at least six for each unit increase in $d$.
The sum of the ratios at fixed $w$ is thus at most
$2^{-6}/(1-2^{-6})=1/63$.

Since $n+3\le m$ for the mixed order $6\cdot2^n<2^m$,
multiplying the targets by $C_2^{m-n-3}$ injects the target
types for fixed $(d,w)$ into groups of order $2^m$ and rank
$m-w-3$. Different $w$ give disjoint target ranks. Summing
the relative weights proves the cumulative bound.
