# A common factor or a full four-dimensional wedge

Let $A\subseteq\bigwedge^2 X^*$ be an $h$-hollowing subspace of
binary alternating forms, with $\dim A=M$, $h+1\le\dim X\le h+2$
and $2h-M\ge8$. Then $A$ contains an $h$-dimensional common-factor
subspace or contains $\bigwedge^2 W$ for some four-dimensional
subspace $W\subseteq X^*$.

Write $x=2^h$, $y=2^{M-h}$, so $x\ge256$ and $y/x\le1/256$.
In codimension two the number of isotropic $h$-spaces for a rank-two
form is $6x-5$, since their two-dimensional annihilators meet its
support plane. There are $3(2^{d-1}-1)$ line incidences, with the
support plane counted three times and every other meeting plane
counted once. The exact fraction
$(6x-5)/{h+2\brack2}_2$ is at most $9/(4x)$. A rank-four form
has only 15 such spaces, the Lagrangians containing its radical,
so its fraction is at most $6/x^2$. Higher ranks give no choices.
In codimension one a rank-two form has only the three annihilator
lines in its support and higher ranks give no choices. The same
bounds apply. As in the
[codimension-three count](common_factor_codimension_three.md),
the rank-two forms $S$ must therefore number at least $13x/30$.

Suppose $A$ contains no full $\bigwedge^2 W$ for four-dimensional $W$.
For any rank-four form $b\in A$, take its four-dimensional support
$W$. If $b=a+(a+b)$ is a sum of rank-two forms, their support planes
are disjoint and together span $W$. Thus $a\in E=A\cap\bigwedge^2 W$,
where $\dim E\le5$ and $b\in E$. Write $q$ for the Pfaffian quadratic
form on the six-dimensional space $\bigwedge^2 W$ and $B$ for its polar
form. The Pfaffian is nonsingular. The conditions on the two summands
are $q(a)=0$ and $B(a,b)=1$, because $q(b)=1$.

The Pfaffian descends to a quadratic function on the affine
hyperplane $B(a,b)=1$ modulo $\langle b\rangle$, since $q(a+b)=q(a)$.
Its polar form on the corresponding translation space
$b^\perp/\langle b\rangle$ is nonsingular of dimension four.
The affine image of $E\cap\{B(a,b)=1\}$ has dimension at most three.
In dimension at most two it has at most four zeros. In dimension
three, the polar form has rank two with one-dimensional radical.
If the quadratic function changes along the radical, half the values
are zero. Otherwise it factors onto a nonsingular binary quadratic
function in two dimensions, with at most three zeros, giving at most
six in dimension three. Each affine quotient point has two lifts.
Thus $b$ has at most 12 ordered decompositions of this type.

There are at most $12xy$ ordered pairs of rank-two forms with disjoint
supports. Some form in $S$ has at least
$13x/30-1-(360/13)y$ neighbors whose sum with it has rank two.
One of its three support lines belongs to at least one third of
these neighbors. Take $T\subseteq S$ to contain all forms having
that line. The displayed bound gives $|T|\ge x/10$.

An outsider meets at most three support planes from $T$, hence
$(|T|-3)(|S|-|T|)\le6xy$. On the interval $x/10\le|T|\le x/3$,
substitution of $|S|\ge13x/30$, $3\le3x/256$, and $y\le x/256$
contradicts this inequality at both endpoints, and thus throughout
by concavity. Hence $|T|>x/3$ and there are at most $19y$ outsiders.
The isotropic loci of all forms outside $T$ then cover less than
$(6+(9/4)\cdot19)/256<1/4$ of the $h$-spaces. The same complementary
subspace argument as in the codimension-three proof gives the
required $h$-dimensional common factor.

For counting the exceptional maps, choosing $W$ and extending its
full six-dimensional wedge space to $A$ costs at most two Gaussian
factors. With $L=\binom d2$, their upper exponent is
$4(d-4)+(M-6)(L-M)+4$. Take the larger of this and the ordinary
common-factor exponent, then add one bit for the two cases.
