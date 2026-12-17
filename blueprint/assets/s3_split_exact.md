# Exact integer computation for the neither-normal split

The [wrapper](run_s3_split_exact.py) supplies the admissible profiles and
cohomology ceilings from the [Python formulas](s3_early_bridge.py) to
the [GMP recurrence](s3_split_exact.cpp). The latter does the chief
factor and whole-layer counts in increasing order of derived exponent,
one rank, slack and action type at a time. Both recurrences preserve
slack. The tables and previous counts for a slack can be discarded
before moving to the next slack. All comparisons with the Higman bound
use exact integer multiplication.

Run from this directory with GMP and its C++ headers installed
and available through `pkg-config`. GMP's headers are included as
system headers, so warnings in them do not stop the build.

~~~sh
(
  build_dir=$(mktemp -d) || exit
  trap 'rm -r "$build_dir"' EXIT
  c++ -O3 -std=c++17 -Wall -Wextra -Werror s3_split_exact.cpp $(pkg-config --cflags gmpxx | sed 's/-I/-isystem /g') $(pkg-config --libs gmpxx) -o "$build_dir/s3_split_exact"
  python3 -B run_s3_split_exact.py 38 48 --binary "$build_dir/s3_split_exact" --derived --collapse-reflections --screen-bits 14 --minimum-deficit 7
)
~~~

The full comparison passes at each of these exponents. The logarithms below are display values. The final block uses the
[rank-six pencil improvement](s3_rank_six_pencil.md).

| Comparison exponent | Logarithm of upper bound | Deficit below Higman |
| --- | --- | --- |
| 38 | 3277.010517179 | 157.573140314 |
| 39 | 3659.031787345 | 73.551958205 |
| 40 | 3892.031787343 | 153.551958229 |
| 41 | 4317.560855240 | 53.022890343 |
| 42 | 4590.560855266 | 129.022934345 |
| 43 | 5055.820254101 | 28.763535515 |
| 44 | 5445.155843896 | 17.427945723 |
| 45 | 5828.157136791 | 38.426674842 |
| 46 | 6254.832470090 | 32.751341544 |
| 47 | 6686.646189326 | 35.937622309 |
| 48 | 7165.654988313 | 19.928834329 |

The default split tracks movement on the Frattini subgroup. The
derived split begins at each abelian seed wholly in the fixed
category, since the abelian derived subgroup is trivial. It then
tracks movement in the derived subgroup along the same
[extension recurrences](s3_split_m30.md). Add the
[fixed-derived bound](s3_fixed_derived_m30.md), evaluated by the
[integer computation](s3_fixed_derived_m30.py), to get the full
comparison in this mode.

The optional reflection collapse treats all reflection ranks $j$
on the order-three fixed block as follows. Use the cohomology
envelope at $j=0$. Its minimum reflection rank on cohomology is at
most that at any $j$, its feasible dimension region contains every
other region, and its fiber bound is at least as large. The seed
counts at $j=0$ allow all flags in that fixed block. When using
the direct class-two count, allow all subspaces in the fixed
quadratic block, but still count the moving quadratic subspaces
by descent over the field of two elements. Thus each $j$ has an
upper bound given by the same recurrence and the result can be
multiplied by the number of possible $j$. Omitting
`--collapse-reflections` evaluates each $j$ separately.

The optional rank screen applies only in the derived split. If the
[fixed-kernel rank bound](s3_moving_kernel_weights_m30.md) for a rank
is already below the specified fraction of Higman, it can replace
the recurrence at that rank and exponent. The computation adds all
these screened counts before making the final integer comparison.
An interval with no rank restriction is required for the integer
deficit check. A restricted run can use `--peak` to report the
largest profile per rank in the order
$(\text{slack},a,j,k,\text{class},\text{first})$, followed by
its approximate mantissa and binary exponent.

Representative uncollapsed Frattini-split counts agree as integers
with the Python reference. The wrapper can check that equality
again with `--verify-python`. The comparison of the two integers
is independent of the rounded logarithms printed for inspection.

The routine `neither_normal_bounds(start, stop, binary)` returns a
dictionary of exact integer upper counts for the inclusive interval.
It uses the same screened, collapsed derived split and suppresses
diagnostic output.
