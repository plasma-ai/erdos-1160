# Absolute nonsolvable subtotals at exponents 33 through 48

For every $33\le m\le48$, the number of nonsolvable groups of
order below $2^m$ is less than $H_m/256$, where $H_m$ is the
largest Higman class-two lower bound for $g(2^m)$. The bound
also applies to the nonsolvable contribution from the upper
half of each comparison interval.

Use the six odd-part classes from the [exponent 28 through 32
comparison](nonsolvable_m28.md). The four marked-presentation
classes have odd parts 15, 21, 45 and 63. For odd part 15,
use the two [marked presentations](nonsolvable_cofactor_fifteen_middle.md)
with one prime-five lift, one involution lift and relator costs
one and three. For odd part 21, use the two
[prime-seven and prime-three presentations](nonsolvable_cofactor_twenty_one.md).
The [odd-part 45 count](nonsolvable_cofactor_forty_five.md) uses ten
quotients and accounts for ordered inversion pairs among their
marked lifts. The [odd-part 63 count](cofactor_sixty_three.md)
uses its six quotient presentations.

For each normal 2-kernel order $2^n$ and rank $d$, the computation
takes the integer upper count from the [fixed-rank
table](nonsolvable_cofactor_twenty_one_small.md). The largest $n$
needed is $42$, since the smallest quotient has order 60. For
$n\le25$, the pure-order cap from the exponent 28 through 32
comparison is also available. At $n=26$, use the smaller of
the table and the [central-extension recurrence](nonsolvable_cofactor_fifteen_m27.md).
For each quotient with ceiling logarithm $b$, multiply the
kernel counts by the corresponding absolute extension weights
at $n+b\le m$. Include the quotient counts themselves at $n=0$.

The [small odd-part refinement](nonsolvable_small_odd_refinement.md)
handles the remaining odd parts below 1024. Feed the same rank
table to its fixed-Sylow encoding, with the improved quotient
counts for odd parts 75 and 105. Its returned gap is the integer
Higman exponent minus a logarithmic upper bound on the whole
small odd-part sum. Subtract the gap from that exponent and
round up to obtain the exponent of an absolute upper count.
For odd parts above 1024, use the [absolute and fixed-Sylow
shell counts](nonsolvable_large_shells_tighter.md) in the same
form as in the exponent 28 through 32 comparison.

The [integer computation](nonsolvable_absolute_33.py) sums these six
absolute counts and compares 256 times their sum with the exact
Higman fraction. Its callable `bound(m)` returns the summed
upper count. The printed logarithms are for display.

```sh
python3 -B nonsolvable_absolute_33.py
```
