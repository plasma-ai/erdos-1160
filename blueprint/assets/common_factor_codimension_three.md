# A common factor at codimension at most three

Let $A\le\bigwedge^2 X^*$ be an $h$-hollowing space over
$\mathbb F_2$ of dimension $M$. Suppose $h+1\le d=\dim X\le h+3$
and $2h-M\ge9$. Then $A$ contains an $h$-dimensional subspace
of alternating forms with a common exterior factor.

Set $x=2^h$ and $y=2^{M-h}$. Since an $h$-hollowing space has
$M\ge h$, we have $x\ge512$ and $y/x\le1/512$. The
[general common-factor argument](strict_nonsaturation_star.md)
uses the fraction of $h$-spaces isotropic for each form. At
codimension at most three those fractions can be counted more
closely.

For rank two, the annihilator of an isotropic $h$-space meets
the support plane of the form. For codimension $c=d-h$, a
uniform $c$-space contains a given line with probability
$(2^c-1)/(2^d-1)$. Taking the union over the three lines in the
support plane gives at most $21/(8x-1)\le8/(3x)$.

For codimension three the total number of $h$-spaces is at least
$3x^3$. A rank-four form has radical dimension $h-1$. An isotropic
$h$-space projects to a line or a Lagrangian plane in the
four-dimensional symplectic quotient. The line choices give 15
spaces containing the radical. For a plane, choose one of 15
Lagrangians, a hyperplane in the radical, and one of four lifts
into the radical modulo that hyperplane. This gives $30x-45$
isotropic $h$-spaces in all. A rank-six form gives only the 135
Lagrangians containing its radical. Higher ranks allow no isotropic
$h$-space. At codimension two rank four gives only 15 choices and
there are more than $2x^2$ total $h$-spaces. At codimension one
rank four and higher allow none. Thus every form of rank at least
four covers at most $11/x^2$ of the $h$-spaces.

Let $S$ be the rank-two forms in $A$. The union of the isotropic
loci covers all $h$-spaces, so $|S|\ge11x/30$. Distinct forms
of rank two add to rank four exactly when their support planes
are disjoint. Every rank-four form has at most 20 ordered
decompositions of this kind, as in the general argument. The
number of ordered disjoint pairs in $S$ is at most $20xy$.
Consequently some $a\in S$ has at least
$11x/30-1-(600/11)y$ neighbors whose sum with $a$ is again rank
two. One of the three lines of its support plane belongs to
at least one third of these neighbors. Take $T$ to be all
rank-two forms containing this line. Then $|T|\ge x/12$.

A support plane missing the common line meets at most three
support planes containing the line. Hence the disjoint-pair
bound gives $2(|T|-3)(|S|-|T|)\le20xy$. If $x/12\le|T|\le x/4$,
the left side exceeds $20xy$. This follows by concavity in
$|T|$ after substituting $|S|\ge11x/30$, $3\le3x/512$, and
$y\le x/512$, checking both endpoints. It follows that
$|T|>x/4$ and $|S|-|T|\le41y$. The isotropic loci of all forms
outside $T$ together cover at most
$(11+(8/3)\cdot41)/512<1/4$ of the $h$-spaces.

If the common-factor subspace had dimension smaller than $h$,
its supports would all lie in one $h$-space of $X^*$. At least
one quarter of the complementary $(d-h)$-spaces miss that
$h$-space, by the Gaussian binomial bound. Their annihilators
would be uncovered by $T$. The strict outside fraction just
proved rules this out.
