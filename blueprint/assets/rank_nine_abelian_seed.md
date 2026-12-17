# A sharper abelian Frattini count for rank-nine seeds

Let $E$ be an abelian group of order 1024 and rank $e$ . The
[abelian Frattini count](abelian_262144.md) uses the fixed group rank
$h=d(E^\tau)$ and the two image sizes $2^a=|(\tau-1)E|$ , $2^b=|(\tau+1)E|$ for
involutions $\tau$ . Any subgroup of $E$ has rank at most $e$ , so all existing
bounds on $h$ can also be capped by $e$ . The cyclic cohomology ranks are
bounded by $e$ for the same reason.

For $e\le7$ , negation has $a=10-e\ge3$ . Split each action image into the
following cases after counting the trivial and negation-generated actions
separately.

- When some non-negation element has $a\ge3$ , use it to bound cohomology. It
  has $b\ge1$ , so the cyclic cohomology rank is at most $\min(e,6)$ . Use the
  full involution list for counting action images.
- Otherwise, every element other than negation has $a\le2$ . When some
  non-negation element has $a=b=2$ or has $a=2$ and $b>2$ , its cyclic
  cohomology rank is at most $\min(e,6)$ . Use the existing list for $a\le2$ and
  allow negation as one additional element.
- In the remaining cases every element differs from identity or negation by an
  endomorphism with image of order at most two. Use this shorter list when some
  non-negation element has $a=2$ . Its cyclic cohomology rank is at most
  $\min(e,7)$ . If all non-negation elements have $a\le1$ , an image containing
  negation could contain only identity and negation. Indeed any other $\tau$
  would have both $a\le1$ and $b\le1$ since $-\tau$ also belongs to the image,
  while $2E$ lies in the sum of the two images and has order at least eight.
  Thus the remaining action images use the original rank-one count.

For $e\ge8$ , the original cases still suffice after capping the fixed group
rank. The types with tabulated involution profiles keep the original profile
count.

The [exact computation](rank_nine_abelian_seed.py) reduces the exponent for the
rank-nine abelian Frattini seed from 467.966719 to 454.384035. The same seed
refinement works for any fixed rank with Frattini subgroup order 1024. Combining
it with the [rank-nine recurrence](rank_nine_2097152.md) gives individual
rank-nine normal-Sylow comparisons at $m=23$ through $29$ , with the respective
base-two exponents

$$
661.247739,\quad 769.217732,\quad 885.215415,\quad 1009.215154,\quad
1141.215122,\quad 1281.215118,\quad 1429.215117.
$$

The bound is less than one eighth of the Higman lower bound throughout this
range except at $m=26$ , where the margin is 1.365850 bits.
