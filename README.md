# Erdős Problem 1160: group counts below powers of two

This Lean 4 project concerns [Erdős Problem 1160](https://www.erdosproblems.com/1160), as cataloged by Thomas F. Bloom. We give a computer-assisted proof and a partial Lean formalization. With no extra hypotheses, Lean proves the problem's inequality for every order up to `2^15`, and at every exponent for every order that none of 12, 32, 56 and 80 divides. These proofs assume no table of group counts. **The full result in Lean remains conditional on four inputs from the written proof.** A clean build and the axiom checks pass, and Comparator accepts the 41 compared theorems with Lean's kernel. A second kernel, con-ron, also accepts them.

Let `g(n)` count the isomorphism classes of finite groups of order `n`. The written proof establishes `g(n) ≤ g(2^m)` for every `m ≥ 0` and `1 ≤ n ≤ 2^m`, with strict inequality when `m ≥ 2` and `n < 2^m`. The written proof is Plasma AI’s and has not been refereed. It uses the classification of finite simple groups and presentation estimates from version 3 of Li and Qiao’s unrefereed preprint. See also [Erdős Problems AI](https://erdosproblems.ai/wiki/problems/group_theory/E1160), Plasma AI’s wiki.

Write `n = 2^a q` with `q` odd. The strict cumulative comparison says that the sum of all counts at positive orders below `2^m` is less than `g(2^m)`. It implies strict pointwise comparison at each of those orders. In the table, `D` means `4a + 16 ≤ 3m` or both `m ≥ 27` and `4a + 12 ≤ 3m`.

| Result | Range | Lean hypotheses and scope |
| --- | --- | --- |
| Pointwise | `m ≤ 15`, strict below `2^15` at `m = 15` | Unconditional |
| Strict cumulative | `7 ≤ m ≤ 15` | Unconditional |
| Pointwise | Every exponent, if none of 12, 32, 56 and 80 divides `n` or if `n` has at most five prime factors counted with multiplicity | Unconditional |
| Pointwise | `m ≥ 16` and `D` | Two simple group facts for orders dividing `n` |
| Strict cumulative for a restricted class | `m ≥ 35740` | Unconditional. Counts all solvable groups and all remaining groups with `7q ≤ m⌊log₂ m⌋` |
| Pointwise and strict cumulative for all orders | `m ≥ 35740` | Two facts about nonabelian finite simple groups |
| Pointwise for all orders | Every exponent | Four inputs from the written proof, outside Comparator |

The two facts are that each nonabelian finite simple group has two generators and that each order admits at most fifteen such groups up to isomorphism. Both follow from the classification of finite simple groups. AxiomMath’s [CFSGCorollary](https://github.com/AxiomMath/CFSGCorollary/tree/22c642fc61d6a010107d71559357365cfc4459cf) proves the two-generator theorem in Lean using [CFSG](https://github.com/AxiomMath/CFSG/tree/b78a4e29973b8eaa19bd9f951f597338d80ff356). Our development imports neither library and assumes both facts explicitly. In `erdos_1160_of_simple_census` they are needed only at divisors of `n`.

The first two inputs to `erdos_1160_of_written_proof` assume the comparison itself at the remaining orders for exponents 16–18 and 19–32. The other two require counting bounds for 33–330 and from 331 onward. The Lean outline in `blueprint/proof.md` gives the precise ranges for further results, including `erdos_1160_of_coprime`.

Plasma AI developed the written proof with GPT-6.2 Sol, Qwen4 Max, and Claude Opus 5.5. GPT-6.2 Sol and Claude Opus 5.5 also contributed to the Lean formalization.

## The argument

Cancellation makes `G ↦ G × C₂` injective on isomorphism classes. For each odd part it suffices to check the largest order below `2^m`. Higman's construction gives a lower bound for `g(2^m)`. Exact counts, extensions and chief factors give upper bounds through exponent 330.

From exponent 331 the proof sums over families of odd parts. The fourth Lean input, `OddPartBounds 331`, contains five bounds. Their sum is at most `7g(2^m)/8` for orders with nontrivial odd part. The paper bounds the solvable and nonsolvable cases for odd parts 9 and 15 together by `g(2^m)/256`. This gives the sharper total `129g(2^m)/256`. Doubling handles the smaller powers of two.

## Literature and scope

The weak inequality appears in Problem 5.71 of the 1999 Budapest booklet. Blackburn, Neumann and Venkataraman ask for strictness in Question 22.16 and credit Pantelidakis with the odd case from exponent 3619. [Budapest booklet](https://web.math.pmf.unizg.hr/~vjekovac/EP/Some_of_Pauls_favorite_problems.pdf) · [Enumeration of Finite Groups, Chapter 22](https://doi.org/10.1017/CBO9780511542756.023)

**Earlier work the proof uses.** The written proof uses the classification of finite simple groups, Higman's construction for the lower bound on `g(2^m)`, Max Horn's compilation of group counts, Burrell's counts at orders 1024 and `3^9`, and presentation estimates from version 3 of Li and Qiao's preprint, which they describe as a work in progress. The Lean development also uses the vendored and adapted code listed under Publication layout. [Li–Qiao, version 3](https://arxiv.org/html/2610.14509v3) · [Horn's compilation](https://groups.quendi.de/) · [Burrell, order 1024](https://davidburrell.github.io/GRPS1024/doc/chap2_mj.html) · [Burrell, order 3^9](https://doi.org/10.1080/00927872.2023.2169706)

**Other earlier results.** Su and Xia and, independently, Li and Qiao prove the strict cumulative comparison for sufficiently large exponents without an explicit threshold. [Su–Xia, Theorem 1.1 and Corollary 8.10](https://arxiv.org/html/2610.11092v1) · [Li–Qiao, Corollaries 1.5 and 15.11 and Proposition 14.5](https://arxiv.org/html/2610.14509v3)

Earlier computations include White's cumulative check at 11, Jack's results through 11, Winter's pointwise comparison through 13 and proof notes by `dannyward630` for each exponent from 12 through 24. We have not independently checked those notes. [White](https://www.erdosproblemaday.com/day/1160-group-count-m11) · [Jack](https://www.erdosproblems.com/forum/thread/1160#post-8713) · [Winter](https://github.com/joostw/erdos-1160-small-m/tree/cc308ed8d1f5cdf6bb1cf7dadd1a8687ce1ad9a7) · [Left to Solve, problem notes](https://lefttosolve.com/api/desk/board?problem=Erdos1160.erdos_1160&since=0)

Guillabert and Camelo give a separate pointwise argument for all exponents. Heugh gives a computer-assisted argument for the weak pointwise inequality at every exponent. Meng gives a strict cumulative argument from exponent 7, derives the full pointwise comparison and supplies a correction to the map in the converse of Guillabert and Camelo’s Lemma 3.3. We have not independently verified these three manuscripts in full. Our written proof is independent of all three. [Guillabert and Camelo](https://github.com/max-otc/crx-erdos-1160/blob/55adde401cba48c5834bb3d6121f05151de1561f/paper/erdos-1160.pdf) · [Heugh, version 5](https://doi.org/10.5281/zenodo.24912759) · [Meng, §3.1](https://github.com/sezryo/open-math-agents/blob/80a2aba1d7f5941071e5945885733ecc55c67743/paper/Meng-Dyadic-Groups.pdf)

Tetrick and Flock and, separately, `siddsrini` released Lean proofs of the eventual weak cumulative inequality. [Tetrick and Flock](https://github.com/manintheandes/erdos-1160-sum/tree/14f67e5137c1195e29519fb540ad6125e7b765ea) · [siddsrini](https://github.com/siddsrini/erdos-1160-sum-lean/tree/f333f523d493cc61393019abc6c068bf61324d08)

## Publication layout

`Challenge.lean` states the 41 theorems selected for comparison using only Mathlib imports. Its 41 `sorry` proofs are deliberate. It copies the definition of `Erdos1160.g` verbatim from [Formal Conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1160.lean).

`Solution.lean` imports the proof development and supplies the 41 theorems selected for comparison, including the three implications with explicit simple group hypotheses. `comparator.json` selects those theorems and the allowed axioms for [Comparator](https://github.com/leanprover/comparator). The build also checks `erdos_1160_of_written_proof` in `Solution.lean`. Its project-specific hypotheses put it outside the Mathlib-only Comparator selection.

`scripts/StatementCheck.lean` sits outside the Lake targets. It checks that `g` is definitionally equal to a local copy of the Formal Conjectures definition and tests it on small orders. It checks the axiom lists of the 41 theorems selected for comparison and the four-input theorem. The guards report any mismatch and stay silent on success. Run it separately from the repository root with `lake env lean scripts/StatementCheck.lean` after building.

The proof development lives under `Erdos1160/`. Start with `Statement.lean` for the predicate in the statements and `Definitions.lean` for `g`, the restricted count `gWith` and the odd part of an order. `FinalAssembly.lean` collects the proofs in the form used by `Solution.lean`.

`WrittenProofInputs.lean` and `Hypotheses.lean` state the four inputs. `Reduction.lean` combines the odd-part estimates.

One vendored library lives under `vendor/`, in its own directory with its upstream license and a provenance README.

- `vendor/OddOrder/` holds 686 unchanged modules from Yawara Ishida's OddOrder at commit `ba8ec35982ceecbd31ca987cbe0cee30477f4883` under Apache 2.0. They supply the Feit–Thompson odd-order theorem, Frobenius's normal `p`-complement theorem and Yoshida's transfer theorem. Lake builds them as a local library. `vendor/OddOrder/README.md` records their provenance. [Pinned OddOrder source](https://github.com/yawara/odd-order/tree/ba8ec35982ceecbd31ca987cbe0cee30477f4883)

`Erdos1160/External/Burnside/` contains four adapted modules from Ian Klatzco and Rado Kirov's Lean proof of Burnside's two-prime solvability theorem, with its license. Klatzco and Kirov credit AI agents for the formalization. [Pinned Burnside source](https://github.com/ianklatzco/odd-order-lean/tree/22f7b889b7919c0487057b928079b79baf4f2e00) The modules `PrescribedSylowProfiles.lean`, `PrescribedSylowChiefFiber.lean`, `PrescribedSylowChiefRecurrence.lean` and `PrescribedSylowChiefPackets.lean` adapt an Apache 2.0 proof from the public Left to Solve work on this problem. They use the theorem of Dolcruz, with chief-series counting by nathanrblum-lab and a representation bound from wispiANt. Their headers record the source. [Pinned source](https://github.com/lefttosolve2/open-math-agents/blob/bdd399ae9a0f63504cc1d82c6154ea4a1460efb3/proofs/Erdos1160.erdos_1160.variants.sum.R3.H1.R1.H3.R3.H1.lean)

The written proof starts at `blueprint/proof.md`. The programs and their recorded outputs sit beside the notes. `paper/` holds the companion paper, `group_counts_below_powers_of_two.tex` and `group_counts_below_powers_of_two.pdf`.

`OrderThirtyTwoLower.lean` adapts the parent tables and 51 central extensions from the [Smallgroups Lean certificates](https://github.com/lixiang90/smallgroups/tree/ac10670581519957a3e3a7c8e1eae0ec44406954/Smallgroups/UsefulTheorems/Order32Certificate). The five source files carry Apache-2.0 notices in their headers.

The Lean formalization, project code, companion paper and blueprint, including the proof notes in `blueprint/assets/`, are licensed under Apache 2.0 (`LICENSE`). Third-party code and external data are subject to their respective terms.

Run `bash blueprint/verify.sh` from the repository root to reproduce the pointwise calculations. Use Python 3.10 or later and GCC or Clang as `c++` with C++17, `unsigned __int128` and integer bit-counting builtins. The script compares temporary outputs with the reference logs. If needed, `horn_counts.py` downloads [Max Horn’s compilation](https://groups.quendi.de/), checks its SHA-256 digest and writes counts through order 50,000 under `.lake/`. `HornTable.lean` lists the totals through 1,024. Separate conditional results assume their correctness via `HornCounts`. None of the 41 compared theorems assumes these counts.

The supplementary involution and order-eight Frattini profile generators require C++20. The pointwise checks do not use the three bundled involution tables. The separate odd-part-three calculation for exponents 38 through 41 uses the GMP C++ bindings and `pkg-config`.

`blueprint/assets/simple_orders.py` computes orders and outer automorphism orders for 241 simple types below `2^29`. The check in `blueprint/chief_terminals.md` compares them with Thomas Breuer’s [Simple Groups by Group Order](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/views/simplebyorder.html).

In Lean, finite checks use `decide` or `decide +kernel`. No proof uses `native_decide`.

`formalization.yaml` records the mathematical sources, authorship, AI use, source fidelity, and review status for a registry submission.

`scripts/` also holds the unchanged checks from the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate).

The Lean and Mathlib versions are fixed by `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The full build includes `Challenge` and therefore reports its intentional `sorry` warnings. The proofs in `Solution` can also be built directly with `lake build Solution`. Lake runs one `lean` process per worker thread, so cap the thread count to fit the available memory, for example with `LEAN_NUM_THREADS=1 lake build`.

## Citation

```bibtex
@misc{PlasmaAI:erdos-1160,
  author = {{Plasma AI}},
  title = {{Erdős Problem 1160: group counts below powers of two}},
  howpublished = {\url{https://github.com/plasma-ai/erdos-1160}},
  year = {2026}
}
```
