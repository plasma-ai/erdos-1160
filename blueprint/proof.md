# The pointwise group-count comparison in Erdős problem 1160

**Theorem.** If $m\ge2$ and $1\le q<2^m$, then $g(q)<g(2^m)$. Here $g(q)$ counts the isomorphism classes of groups of order $q$.

The endpoint $q=2^m$ gives equality. At $m=0$ there is only $q=1$, and at $m=1$ both possible orders have one group. Thus the theorem implies the requested weak inequality for every $m$. The proof uses explicit counts of finite group families and exact arithmetic in the finite ranges. In concurrent work, Su and Xia and Li and Qiao each proved the strict cumulative inequality for sufficiently large $m$, which implies the pointwise comparison. [Problem statement](https://www.erdosproblems.com/1160) · [Su and Xia, Corollary 8.10](https://arxiv.org/html/2610.11092v1) · [Li and Qiao, Corollary 15.11](https://arxiv.org/html/2610.14509v3#S15.Thmtheorem11)

The [Lean proof outline](#lean-proof-outline) follows the written argument.

Run `bash blueprint/verify.sh` from the repository root to compare fresh results with the reference logs and tables. The script writes its results to a temporary directory. Run the individual commands below from `blueprint/` to inspect their output. To regenerate a log for review, redirect the output to a new file and compare it with the reference using `diff -u`.

## Reductions

Direct product with $C_2$ is injective on isomorphism classes by the Krull–Remak–Schmidt theorem. For an even order $k$, the cyclic group of order $2k$ lies outside the image. This gives the desired comparison for all powers of two and shows that $g(2^m)$ is nondecreasing. For a fixed odd part $h>1$, write $b=\lceil\log_2 h\rceil$. At exponent $m$ it suffices to count groups of order $2^{m-b}h$ when $b\le m$. Every smaller order with that odd part maps injectively to it by taking a direct product with an elementary abelian group. [Cancellation argument](assets/order_4096.md)

The absolute comparisons use Higman's explicit family. For $d+w=m$, $D=d(d+1)/2\ge w$, let
$$
H(d,w)=
\frac{\prod_{i=0}^{w-1}(2^D-2^i)}
{|\mathrm{GL}(d,2)|\,|\mathrm{GL}(w,2)|}.
$$
Spanning power and commutator data define a group of nilpotency class at most two on the given elementary quotient and kernel. Its square subgroup is the indicated kernel, so an isomorphism induces basis changes on quotient and kernel. This bounds the number of data describing an isomorphism class by the denominator. In particular $H_m=\max_{d+w=m,\ D\ge w}H(d,w)\le g(2^m)$. Several certificates use one specific value of $d$ in place of the maximum. [Construction and count](assets/order_4096.md#order-4096) · [Derivation of $J(m)$](base_and_odd.md#odd-orders-at-every-exponent)

## Finite orders through exponent 32

The comparison through $m=14$ follows from the classified small groups and explicit central-extension counts. The odd-order calculation checks all 524,288 odd orders below $2^{20}$. From $m=21$ the odd-order theorem makes every group in that family solvable, and the explicit elementary-extension bound puts their sum below $g(2^m)$. This covers all odd orders. [Base cases and odd orders](base_and_odd.md)

At $15\le m\le18$, an enumeration of every new order below $2^m$ gives upper bounds at most $0.4795$, $0.4510$, $0.3009$ and $0.6850$ times the corresponding Higman lower bound, respectively. The command `python3 -B small_cases_screen.py` prints the four ratios. Cancellation handles the lower endpoint of each interval. [Small-case proof](small_cases.md) · [Four exact checks](small_cases_screen.log) · [Pointwise interval bounds](pointwise_intervals_15_18.md)

For $19\le m\le32$, count solvable groups by choosing an elementary abelian minimal normal subgroup, its action, and its extension class. An irreducible module of dimension $r$ is a quotient of the permutation module on the cosets of a Sylow $p$-subgroup, giving at most $[H:P]/r$ module types. Cohomological restriction to $P$ is injective. Recording the rank increase of the new Sylow subgroup further reduces the dimension needed for its extension count. The resulting recurrence and its uniform upper estimate leave 147 orders for individual treatment. All of their odd parts are at most 31. The command `python3 -B mixed_finite.py` lists those orders. [Derivation and residual orders](mixed_finite.md) · [Integer output](mixed_finite.log)

For $19\le m\le29$ the same recurrence also controls nonsolvable groups outside the residual orders. Strip elementary abelian factors until the solvable radical is trivial, then charge the terminal socle and its outer extension against the same numerical recurrence. The nonsolvable contribution is less than $0.020201$ times that recurrence, so the half-Higman threshold leaves room for all groups. Among the residual odd parts only 15 and 21 can support a nonsolvable group. For these two odd parts the nonsolvable count on $19\le m\le27$ is at most $2^{-39}g(2^m)$. For all odd parts on $28\le m\le330$ a separate argument gives at most $2^{-19}g(2^m)$ at each order. [Terminal groups](chief_terminals.md) · [Chief-factor recurrence bounds](finite_chief_factor_bounds.md) · [Nonsolvable comparison](nonsolvable_middle.md)

At odd part three, the Sylow cases are exhaustive. If either Sylow subgroup is normal, the group is a coprime semidirect product. Otherwise the coset action on three points has image $S_3$. The kernel is a binary group, and counting the rotation, a lift of a transposition and its square bounds the number of groups over it. For $19\le m\le28$ this gives a neither-normal contribution below $H_m/4096$, using a specified Higman family. For $29\le m\le32$ a separate calculation compares this contribution with the lower bound at each exponent. [Neither-normal proof and counts](finite_s3_extensions.md) · [Transition exponents](transition_29_32.md)

For $19\le m\le22$ the normal Sylow groups at odd part three have counts at most $2^{344},2^{408},2^{485},2^{573}$, respectively. The command `python3 -B exceptions_19_22_cofactors.py` prints the upper exponents. The corresponding integer floors of $\log_2H_m$ are $356,422,498,583$. At the other six residual odd parts the same finite proof gives solvable counts below $H_m/8$, leaving room for the nonsolvable contribution at odd part fifteen. [Proof and all small-cofactor inequalities](exceptions_19_22.md) · [Upper exponents](exceptions_19_22_cofactors.log)

For $23\le m\le28$ the normal Sylow proof compares two-dimensional central extensions to $g(2^m)$ on the suitable ranks and bounds the complementary groups by an absolute count of central quotients. The first part costs at most $g(2^m)/4$, and the second costs at most $H_m/16$. Combining the second part with the neither-normal layer bound gives an absolute contribution below $H_m/2^{15}$. The total is below $g(2^m)$. [Normal Sylow proof](exceptions_23_28.md) · [Neither-normal layer bound](exception_s3_layers.py)

For $m=29,30,31,32$ the same division costs at most $g(2^m)/4$ plus an absolute remainder below $2^{1425},2^{1586},2^{1780},2^{1976}$, respectively. The neither-normal remainders are below $2^{1392},2^{1592},2^{1753},2^{1956}$. The designated Higman family at these exponents exceeds $2^{1442},2^{1611},2^{1792},2^{1982}$. The command `(python3 -B transition_s3.py && python3 -B transition_normal.py)` prints the two sets of bit lengths. Adding both remainders to the relative contribution gives less than $g(2^m)/3$ at each of the four orders with odd part three. [Transition argument](transition_29_32.md) · [Recorded bit lengths](transition_counts.log)

There are 147 exceptions in the chief-factor screen. Fourteen have odd part three, treated above. Eight have composite odd part at exponents 19 through 22, also treated above. Of the remainder, 83 have prime odd part at least five. At a fixed prime the actions on the Frattini quotient of the binary kernel and the possible lifts give an upper bound at each kernel rank. Summing with the binary rank bounds gives $g(2^a q)<H_m/2$ in all 83 cases, where $q$ is the odd prime and $a=m-\lceil\log_2 q\rceil$. The command `python3 -B mixed_prime.py` prints the minimum margins. The tightest of all 126 prime comparisons occurs at $m=32$ and odd part seven, where the upper bound is below $2^{1961}$ and $H_{32}\ge2^{1982}$. [Prime proof](mixed_finite.md#removing-every-remaining-prime-cofactor-above-three) · [Exact prime comparisons](mixed_prime.log) · [Binary rank bounds](other_odd_23_32.md#absolute-counts-of-binary-kernels)

The final 42 exceptions have odd part 9, 15, 21, 25 or 27 at $23\le m\le32$. The command `python3 -B other_odd_23_32.py` prints the comparison for each order. The two absolute counts of extensions of a fixed binary kernel give a solvable contribution at most $3H_m/2^{23}$ at every such order. Burnside's two-prime theorem covers all groups at odd part 9, 25 or 27. At 15 and 21 adding the nonsolvable bound above still gives a strict inequality. The prime and composite calculations draw from the same 435-row binary rank table through order $2^{29}$. [Composite proof and binary rank recurrence](other_odd_23_32.md) · [42 exact comparisons](other_odd_23_32.log) · [Rank table](other_odd_23_32_ranks.tsv)

## Exponents 33 through 330

For even orders with odd part $h\ge5$ the fixed-order solvable comparison gives at most $5g(2^m)/8$. The nonsolvable comparison for each order gives at most $2^{-19}g(2^m)$. These fractions add to less than one at the same order. The comparisons count extensions over a fixed Sylow 2-subgroup, use the simple socle catalogue when the quotient has trivial solvable radical, and treat the small odd parts individually. The fixed-order inequalities cover all 37,434 orders left after the estimates for whole intervals, as counted by `python3 -B mixed_screens.py`. At odd part three, a separate count of normal Sylow groups and extensions with quotient $S_3$ gives at most $g(2^m)/256$ at each order. Feit and Thompson's theorem gives a zero nonsolvable count at odd orders. Each of the three odd-order categories contributes less than $g(2^m)/4$, so each odd order satisfies the $5g(2^m)/8$ bound. [Solvable comparison](solvable_mixed_orders_33_330.md) · [Nonsolvable comparison](nonsolvable_middle.md) · [Mixed-order bounds](mixed_order_bounds_33_330.md) · [Odd part three](relative_three.md) · [Odd-order estimates](assets/odd_order_comparison.md)

The common binary inputs bound the number of groups of order $2^n$, both overall and at fixed rank. Li and Qiao's joint presentation estimate counts the power and commutator arrays for fixed recorded Sims data and a fixed core breadth sequence. Counting the leading alternating maps and controlling the multiplicities under changes of basis gives the finite tables. The tables contain 318 ordinary entries, 122 refined entries, 4,661 tower entries and 1,845 defining-commutator entries. The fixed-rank calculations have a separate proof of their additional coordinate savings. [Li and Qiao, Theorem 6.3](https://arxiv.org/html/2610.14509v3#S6.Thmtheorem3) · [Presentation proof](tail_presentation.md) · [Finite table proof](finite_binary_tables.md) · [Fixed-rank tables](fixed_rank_tables.md) · [Mixed-order rank bounds](mixed_order_rank_counts.md) · [Explicit 2-group bounds](two_group_counts.md)

## Exponents from 331

For $m\ge331$, count all orders below $2^m$ with nontrivial odd part together. The five entries below are upper fractions of $g(2^m)$. The stated lower cutoffs ensure they all apply. The [joint comparison](tail_nine_fifteen.md) bounds rows three and four together by $1/256$ from $m=99$. The separate allowances match the hypotheses in Lean.

| Family | Cutoff used | Fraction |
| --- | ---: | ---: |
| Odd part three | 320 | $1/8$ |
| Odd part five, seven, eleven or thirteen | 331 | $1/8$ |
| Solvable, odd part nine or fifteen | 99 | $1/8$ |
| Nonsolvable, odd part fifteen | 99 | $1/4$ |
| Odd part at least seventeen | 328 | $1/4$ |

Burnside's two-prime theorem covers the solvability assertion at odd part nine. The total bound is $7g(2^m)/8$. The low-rank normal Sylow calculation for odd part three follows from a single increasing rational function for every kernel exponent from 265. The large-exponent paper of Li and Qiao supplies the indicated presentation estimates. The explicit cutoff in this comparison comes from applying them to these families. [Five family proofs](assets/pointwise_cutoff_331.md) · [Odd part three low ranks](normal_sylow_tail.md) · [Odd parts nine and fifteen](tail_nine_fifteen.md) · [2-group presentation estimates](two_group_counts.md) · [Li and Qiao, version 3](https://arxiv.org/html/2610.14509v3)

The large odd parts share one allowance across solvable and nonsolvable groups. In the simple-group estimate used there, the ATLAS order and outer automorphism group of $\operatorname{PSp}_8(2)$ supply the symplectic case with parameters $(4,2)$ excluded by Byott's Table 2. Pure powers follow from cancellation, and every other order falls into one of the strict comparisons above. This proves the theorem. [Tail assembly and classification checks](cumulative_tail_331.md) · [Exact arithmetic at the cutoff](pointwise_cutoff_331.log)

## Computations and case division

The case division gives the bounds for each exponent and odd part, including the terminal exponents 18, 32 and 330. [Complete case division](pointwise_case_division.md)

The checkers use Python 3.10 or later. The native helpers use GCC or Clang, available as `c++`, on a target that supports `unsigned __int128` and the integer bit-counting builtins. Use C++17 except when regenerating the [abelian involution profiles](assets/abelian_262144.md) and [order-eight Frattini profiles](assets/normal_rank_thirteen_m26.md), which require C++20. The [odd-part-three check for exponents 38 through 41](assets/cofactor_three_m38_41.md) requires GMP with the C++ bindings. Check that `pkg-config --cflags --libs gmpxx` finds them.

From the repository root, run the [pointwise checks](verify.sh) with assertions enabled.

```sh
bash blueprint/verify.sh
```

On the first run the script downloads [Horn’s counts](https://groups.quendi.de/) and checks the source and extract digests. Later runs use the verified copy in `.lake/` and need no network. The script runs the checks in sequence, compares fresh results with the reference files and stops at the first failure. It leaves the reference files unchanged.

[`exceptions_19_22_rank.py`](exceptions_19_22_rank.py) reads [the orbit table](exceptions_19_22_gl.tsv). [`mixed_prime.py`](mixed_prime.py) and [`other_odd_23_32.py`](other_odd_23_32.py) read [the binary rank table](other_odd_23_32_ranks.tsv), and the composite checker also reads [the chief-factor output](mixed_finite.log). For exponents 23 through 28, [`exception_s3_layers.py`](exception_s3_layers.py) reads [the normal Sylow output](exception_normal_verified.log).

The simple-group census and terminal checker run offline using the same table of group orders and outer automorphism group orders. [Order formulas](assets/simple_orders.py) · [Catalogue source and verification](chief_terminals.md#terminal-counts)

The small-exponent proof bounds the number of groups of order $2^{16}$ and Frattini rank seven by counting their lower central layers directly. The linked proofs also give the finite normal Sylow estimates. The presentation estimates are from version 3 of Li and Qiao's preprint. The Lean project records its formalized statements. [Small-exponent check](pointwise_intervals_15_18.md) · [Binary ranks and finite exceptions](binary_normal_sylow_seeds.md) · [Normal Sylow groups at exponents 23 through 28](normal_sylow_23_28.md) · [Normal Sylow groups at exponents 29 through 32](normal_sylow_29_32.md) · [Lean project](../README.md)

## Lean proof outline

The theorem above is the conclusion of the written proof. [`Challenge.lean`](../Challenge.lean) states 41 results for comparison. [`Solution.lean`](../Solution.lean) proves those results and gives a separate reduction of the full weak pointwise comparison, `erdos_1160_of_written_proof`. Two hypotheses assume the weak comparison for the remaining orders at exponents 16 through 18 and 19 through 32. The other two require counting bounds at exponents 33 through 330 and from 331 onward. Lean does not discharge them.

1. [Cancellation](../Erdos1160/Cancellation.lean) and [doubling](../Erdos1160/PowerMonotone.lean) give the reduction to the first power of two at least as large as the order. [Li and Qiao's refinement of Higman's lower bound](../Erdos1160/HigmanBound.lean) gives a common comparison value.
2. [`CumulativeFifteen.lean`](../Erdos1160/CumulativeFifteen.lean) proves the weak pointwise comparison through exponent 15. The strict cumulative bounds cover exponents 7 through 15. At exponent 15, the [last simple group count](../Erdos1160/Order20160Conclusion.lean) concerns order 20160.
3. The interval tests below restrict the orders in the first three hypotheses. For exponents 16 through 18, the [comparison table](../Erdos1160/IntervalChiefTable.lean) and separate families of estimates discharge further cases.
4. For the final hypothesis the [odd-part reduction](../Erdos1160/Reduction.lean) uses five bounds from exponent 331. A separate [restricted cumulative theorem](../Erdos1160/CumulativeRestricted.lean) from exponent 35740 counts all solvable groups below the cutoff and the nonsolvable groups of odd part `q` satisfying `7q ≤ m⌊log₂ m⌋`.

The [finite case proofs](lean_cases.md) give the order counts and the exact interval tests. The [comparison targets](lean_cases.md#comparison-targets) list the 41 theorem names by family.

### Pointwise and cumulative results

For `1 ≤ n ≤ 2^m`, Lean proves the weak comparison at **every exponent** in each of the following cases.

- None of `12`, `32`, `56` and `80` divides `n`.
- The order `n` has at most five prime factors counted with multiplicity.
- The order is `2^a p` with `p` prime and `p > 2^a`.
- The order is `p^a b` with `p` an odd prime, `1 ≤ b ≤ 1024`, `p ∤ b` and no divisor of `b` greater than one congruent to one modulo `p`. This includes `b < p`.

The last case follows from a bound for groups with a normal subgroup of odd order and index at most 1024. For orders with at most two distinct prime divisors, the comparison holds if `m ≤ 15`, `m ≥ 35740`, `4v₂(n) + 16 ≤ 3m`, or `m ≥ 27` and `4v₂(n) + 12 ≤ 3m`, where `v₂(n)` is the exponent of two in `n`. The same ranges apply to the number of solvable groups of any order `n`.

Write `n = 2^a q` with `q` odd. If `q` is coprime to `2^i − 1` for every `1 ≤ i ≤ a`, `erdos_1160_of_coprime` proves the weak comparison in those ranges and also when both `a + 12 ≤ m` and `6a + 22 ≤ 5m`.

For `m ≥ 35740`, Lean proves a **strict cumulative bound for a restricted class of groups** without either simple group hypothesis. Sum over `1 ≤ n < 2^m`, counting every solvable group and also every nonsolvable group whose order has odd part `q` with `7q ≤ m⌊log₂ m⌋`. The total is strictly less than `g(2^m)`. In particular, the strict pointwise comparison holds throughout that range of odd parts.

For `m ≥ 35740`, the [full cumulative comparison](../Solution.lean) assumes two facts about nonabelian finite simple groups. Each has two generators and at most fifteen isomorphism types occur at any order. Both follow from the classification. The [bound for powers of two](../Erdos1160/HigmanSimsFinite8192Endpoint.lean) and the [radical count](../Erdos1160/RadicalPointwiseTail.lean) enter the proof as explained in the paper.

### The four hypotheses and related reductions

- [`WrittenProofInputs.lean`](../Erdos1160/WrittenProofInputs.lean) defines `PointwiseSixteenToEighteen` and `PointwiseNineteenToThirtyTwo`, the comparisons in those two exponent ranges. Its `MiddleBounds` gives bounds of `5/8` and `2^(−19)` of `g(2^m)` on the solvable and nonsolvable counts at orders of odd part at least five, plus `1/256` on the total at odd part three, for `33 ≤ m ≤ 330`. [`Hypotheses.lean`](../Erdos1160/Hypotheses.lean) defines `OddPartBounds 331`, the five bounds on sums for `m ≥ 331`. They cover odd part three, the odd parts `5, 7, 11, 13`, the solvable and nonsolvable groups with odd part nine or fifteen, and odd parts at least seventeen. [`Reduction.lean`](../Erdos1160/Reduction.lean) combines the odd-part bounds.
- [`PointwiseReductions.lean`](../Erdos1160/PointwiseReductions.lean) gives other conditional pointwise results. In [`CumulativeReductions.lean`](../Erdos1160/CumulativeReductions.lean), `erdos_1160_variants_sum_of_inputs` gives the eventual weak cumulative comparison and `erdos_1160_sum_of_inputs` gives the strict cumulative comparison from `m = 7`, each with explicit assumptions.

### Interval orders and prime factors

- For `16 ≤ m ≤ 330`, `IntervalOrder` restricts the inputs to `2^(m−1) < n < 2^m` with at least six prime factors counted with multiplicity and at least one of `12`, `32`, `56` and `80` dividing `n`. The proof takes the least power of two at least `n` and uses monotonicity for all larger powers.
- [Prime transfer](../Erdos1160/SmallCofactorTransfer.lean) removes a further family from those intervals. Write `n = pq` with `p` an odd prime, `p ∤ q` and `q < 8192`. If every divisor `d > 1` of `q` congruent to one modulo `p` has `p(q/d)` coprime to `p−1`, then `g(n) < g(2^m)` for every `m ≥ 16`.
- For every odd prime `p`, [the strict comparison](../Erdos1160/PrimeBinaryInterval.lean) holds when `a ≤ 15`, `m ≥ 16` and `2^a p ≤ 2^m`. A [recurrence by rank](../Erdos1160/BinaryRankStep.lean) bounds the number of binary kernels. At [orders 49,152 and 98,304](../Erdos1160/OddThreeRankCount.lean) the reflection and its square are counted together, since the reflection fixes its own square.
- For odd part `9` or `15`, [the strict comparison](../Erdos1160/NineFifteen.lean) holds for `16 ≤ m ≤ 18`. For both [nine](../Erdos1160/OddNineRanks.lean) and [fifteen](../Erdos1160/OddFifteenRanks.lean), the proof sums extension counts by the generator rank of the largest normal two-subgroup.
- For every odd prime `p`, the [prime-square comparison](../Erdos1160/PrimeSquareBinaryInterval.lean) proves `g(2^a p²) < g(2^m)` when `16 ≤ m ≤ 18` and `2^a p² ≤ 2^m`. At five the order of two modulo five gives a tighter bound on the actions on the binary kernel.

### Simple factors and chief factors

- When `m ≥ 16` and either `4v₂(n) + 16 ≤ 3m` or both `m ≥ 27` and `4v₂(n) + 12 ≤ 3m`, an order `n` can remain in `IntervalOrder` only if [the Sylow tests](../Erdos1160/IntervalSimpleDivisors.lean) leave a possible nonabelian simple order other than 60 among the divisors of `n`. The [character equations](../Erdos1160/SimpleCharacterTest.lean) and the tests on pairs of normalizers use the same Sylow counts. If the initial character search forces a Sylow subgroup of prime order to equal its centralizer, the [involution equations](../Erdos1160/IntervalCharacterMoments.lean) use the resulting normalizer order. If no divisor survives, the alternating group on five points supplies both simple group hypotheses of the estimate.
- In the same ranges, [the socle count](../Erdos1160/IntervalSocleBound.lean) tests each divisor `d > 1024` of `n` with at least three distinct prime factors. If no product of two possible simple orders divides `d`, the socle of a group of order `d` with trivial solvable radical must be simple. The [class and automorphism bounds](../Erdos1160/IntervalFactorBounds.lean) for the listed simple factor orders then give a count to compare with the cubic estimate at `d`.
- Both the socle count and the chief factor recurrence use [three further tests](../Erdos1160/IntervalSimpleActions.lean). Two test permutation degrees using Sylow subgroups and intersections of Sylow subgroups of prime-square order. The third tests the involution equations when the Sylow two-subgroups have order four.
- The [chief factor recurrence](../Erdos1160/IntervalChief.lean) works throughout the intervals. It tabulates bounds over the divisors of `n` when no product of three possible simple orders divides `n`. At eleven small quotients the recurrence uses bounds proved directly. Each other nontrivial row counts groups with trivial solvable radical by their [one or two simple socle factors](../Erdos1160/IntervalSoclePairs.lean) and bounds the other groups by extensions of smaller quotients. The simple groups of order `n` enter once, so a separate bound for them suffices if the table leaves enough room.

### Sylow subgroups and character restrictions

These tests concern possible nonabelian simple groups of even order.

- The [marked Sylow subgroup bound](../Erdos1160/IntervalSylowMark.lean) gives both class and automorphism bounds at 27 orders. For a subgroup containing a Sylow subgroup of order `p^a`, the index over that Sylow subgroup divides `n / p^a`. Testing these divisors bounds the number of additional generators.
- At 20 more orders the [action on the Sylow subgroups](../Erdos1160/IntervalSuccessor.lean) has degree `p + 1`. A Sylow subgroup of order `p` and an involution outside its normalizer generate the group. Counting the possible involutions gives the class bound. The order of the normalizer excludes six of these orders.
- At 16 orders we can [choose the prime orders of the generators separately](../Erdos1160/IntervalMixedBound.lean). Choose the first outside the normalizer of the marked subgroup. If the resulting subgroup is proper, its coset action can reduce the degree needed to count both generators.
- At seven further orders, if the two elements and the Sylow subgroup still generate a proper subgroup, [repeat the count](../Erdos1160/IntervalStagedBounds.lean) at the smaller degree given by its coset action.
- For Sylow subgroups of order `p^2`, [the intersection test](../Erdos1160/PrimeSquareDegree.lean) counts conjugates of a shared subgroup of order `p`. At `p = 11` the [normalizer quotient](../Erdos1160/SharedEleven.lean) excludes seven orders. At `p = 7` [counting paths of length two](../Erdos1160/PrimeSquareDistance.lean) gives small permutation degrees at three orders.
- The [normalizer counts](../Erdos1160/IntervalSylowConflicts.lean) exclude simple groups at five orders. If two Sylow subgroups normalize each other, counting their conjugates in each normalizer gives two expressions for the order of the same intersection.
- When a self-centralizing Sylow subgroup of prime order has twice its order as normalizer, [divisibility from the class product](../Erdos1160/IntervalCentralDivisibility.lean) excludes two orders. At [order 124,992](../Erdos1160/Order124992Involutions.lean) two primes give incompatible restrictions on the same involution centralizer. The [involution equations](../Erdos1160/IntervalOddCentralizers.lean) exclude two more orders.
- In a finite simple group of even order, if a Sylow subgroup has odd prime order and an odd number of conjugates, [its centralizer has even order](../Erdos1160/SylowParity.lean). This excludes five orders. At [seven more orders](../Erdos1160/IntervalKleinOrders.lean), the centralizers and character degrees must also agree with the involution section.

### Exponent fifteen in Lean

The [finite count](../Erdos1160/PointwiseFifteenExceptions.lean) reduces both strict comparisons to a bound of `2^152` on the number of simple groups of order 20160 up to isomorphism. The [rank-nine and rank-ten counts](../Erdos1160/OddFifteenPointwise.lean) count disjoint classes by Frattini quotient dimension and give `g(2^15) ≥ 2^(6269/40)`. For groups with a proper subgroup of order greater than 360, [permutation actions](../Erdos1160/Order20160Reduction.lean) give a bound of `2^150`.

If every proper subgroup has order at most 360, the number of Sylow five-subgroups is 336 or 2016. In the first case, [a generating pair and an action on 56 points](../Erdos1160/Order20160ThreeSeven.lean) give at most `2^136` classes. In the second case, [intersections of distinct Sylow two-subgroups](../Erdos1160/Order20160BinaryOverlap.lean) have order at most four. The number of Sylow two-subgroups must then be one modulo sixteen, but the only possibilities are 105 and 315. Thus the [total bound](../Erdos1160/Order20160Conclusion.lean) is `2^150 + 2^136`.

At order 21600, [the fixed point count](../Erdos1160/Order21600Simple.lean) forces a Sylow subgroup of order 25 to share 12 nonidentity elements with other Sylow subgroups. Its normalizer acts through a group of order four. The shared elements must lie in two subgroups of order five, a contradiction.

At order 28224, [the Sylow argument](../Erdos1160/Order28224Quotient.lean) rules out a simple group. The normalizer of a shared subgroup of order seven would have a quotient of order 112 with eight self-centralizing Sylow seven-subgroups.

At order 28800, [two cases](../Erdos1160/Order28800Simple.lean) rule out a simple group. If two Sylow five-subgroups share a subgroup of order five, counting conjugates through a second shared subgroup gives a contradiction. Otherwise the normalizer acts by inversion and the identity. The resulting character degrees cannot satisfy the congruences modulo 25.

At order 29120, [the count in Lean](../Erdos1160/Order29120SimpleCount.lean) gives at most `2^89` simple groups up to isomorphism. The proof counts involutions to obtain a faithful action on 65 Sylow two-subgroups. The group is determined by the regular action of a group of order 64, an automorphism of order seven and a permutation inverting that automorphism.

At order 32400, [the incidence bound](../Erdos1160/FiveLineDistance.lean) counts conjugate subgroups of order five up to distance two. Two noncommuting elements of order five have at most one common subgroup of order five centralizing them. This leaves one possible normalizer order, which [the centralizer argument](../Erdos1160/Order32400Simple.lean) excludes.

The character argument excludes simple groups at 72 other orders. For a prime `p` dividing the order exactly once, restrict irreducible characters to a Sylow `p`-subgroup and average over its centralizer complement. Orthogonality fixes the inner products of the rows of multiplicity differences. These equations and divisibility conditions on the degrees leave a finite search. The class multiplication formula gives a further condition on the traces at an involution. It counts the ways to write elements of a given conjugacy class as products of two conjugate involutions. Counting pairs of an involution and a Sylow subgroup that it inverts gives a divisibility condition on this product count.

For a Sylow two-subgroup of order four, averaging over an odd complement in an involution centralizer gives a column of squared norm four. Only three nonprincipal characters occur. Their degrees and involution traces determine the same class product count, which can also be computed inside the centralizer.

### Families of odd parts and the comparison table

- For [odd parts 33, 39, 51, 55 and 57](../Erdos1160/SylowLiftOrders.lean), one table per odd part gives strict comparisons at exponents 16 through 18. The [restricted recurrence](../Erdos1160/SylowLift.lean) counts only groups with a nonnormal Sylow subgroup until the kernel order allows its image to become normal.
- For [odd part 35](../Erdos1160/SolvableInterval.lean), the solvable recurrence excludes every binary chief factor of order four. This completes the six products of distinct odd primes between 32 and 64 for exponents 16 through 18.
- For [odd part 21](../Erdos1160/OddTwentyOneInterval.lean), a subgroup of order 21 and one extra element generate each nonsolvable quotient by the binary core. The [same extension bound](../Erdos1160/OddTwentyOneMarkedCount.lean) applies at quotient orders 168 and 336.
- For [odd part 27](../Erdos1160/OddTwentySevenInterval.lean), one estimate covers exponents 16 through 18. The proof splits the count according to the normal three-subgroups and the quotient by the binary core. The [affine quotient](../Erdos1160/OddTwentySevenAffine.lean) reduces the generator bound for a Sylow two-subgroup of order `2^a` to `a - 2`.
- The [comparison table](../Erdos1160/IntervalChiefTable.lean) combines the bounds with [character and divisor tests](../Erdos1160/IntervalChiefCheck.lean) to prove strict comparisons at 166 distinct orders, with 50 at exponent 16, 42 at 17 and 74 at 18.
- For `1 ≤ n ≤ 2^m` with `m ≤ 18` and odd part below 64, [pointwise_of_small_odd_part](../Erdos1160/WrittenProofInputs.lean) proves `g(n) ≤ g(2^m)` except possibly at `46080`, `64512`, `92160`, `129024`, `184320`, `196608` and `258048`.

### Guide to the proof files

The following modules are in `Erdos1160/`.

- `Cancellation.lean` and `PowerMonotone.lean` prove cancellation and the doubling and dyadic comparisons. `HigmanCount.lean` and `HigmanBound.lean` give the lower bound.
- `FourTimesOddPointwise.lean`, `FiveFactorPointwise.lean` and `FourFactorPointwise.lean` give pointwise comparisons valid at every exponent. `BinaryExponentPointwise.lean` and `OddNormalSubgroupPointwise.lean` give the divisibility and normal subgroup tests.
- `PointwiseFifteenExceptions.lean` reduces the comparison at exponent fifteen to the simple group count at order 20160. `FifteenSimpleCensus.lean` accounts for the other orders. `Order20160Conclusion.lean` proves the last bound and `CumulativeFifteen.lean` combines the comparisons through exponent fifteen.
- `PrimeFusionTransform.lean` and `ExceptionalCharacterRows.lean` give the character equations and their integral solutions. `CharacterRowCriterion.lean` justifies the degree search. `ComplementMoment.lean` and `InverterMoments.lean` give the class product constraints. `JointMoments.lean` applies them to two classes with the same degree data. `DegreeThreeAction.lean` rules out degree three when the Sylow three-subgroup has order larger than its index.
- `KleinFusion.lean` constructs the odd complement. `KleinColumn.lean` and `KleinMoments.lean` give the equations for the three characters. `KleinSearch.lean` proves the finite test. `FifteenCharacterExclusions.lean` collects the 72 exclusions.
- `SolvableChiefCubic.lean` and `RadicalChiefCubic.lean` prove the cubic estimates. `WeightedSocleCensus.lean` sums over products of simple factors. `SimpleChiefPointwise.lean` gives the local simple group criterion. In the same cubic ranges for `m ≥ 16`, Lean bounds the count without simple group assumptions when the quotient by the solvable radical has order at most 1024 or its socle is a product of alternating simple groups.
- `MarkedOddPointwise.lean` bounds group counts relative to the count of Sylow two types. `SmallOddPartSumJoin.lean` and `CumulativeRestricted.lean` give the unconditional sum bound for solvable groups and groups with bounded odd part.
- `OddKernelLifts.lean` counts extensions with odd kernel. `OddCenterOuterLifts.lean` and `TrivialBinaryCoreCensus.lean` apply that count to the solvable radical. `RadicalPointwiseTail.lean` combines the estimate with the marked Sylow and large odd-part bounds.
- The `Order*.lean` modules count groups at specific orders. Start with `PointwiseNine.lean` for the early pointwise comparisons, and `StrictSevenFull.lean` and `CumulativeFifteen.lean` for the endpoints of the finite cumulative range.
- `IntervalChief.lean` and `IntervalChiefTable.lean` give strict comparisons at 166 orders for exponents 16 through 18.
- `WrittenProofInputs.lean` and `Hypotheses.lean` state the four inputs for the unrestricted comparison. `Reduction.lean` assembles the odd-part estimates. `PointwiseReductions.lean` and `CumulativeReductions.lean` give other conditional reductions.
