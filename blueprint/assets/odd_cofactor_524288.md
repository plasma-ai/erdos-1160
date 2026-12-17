# Odd cofactors 9 and 15 at m=19

The Sylow coset image argument in [`odd_cofactor_262144.md`](odd_cofactor_262144.md) begins with
a solvable group of order $2^b h$, where $h\in\{9,15\}$. Its Fitting
subgroup classification and extension count hold for arbitrary $b$.
Set $b=15$ and use the rank bounds from [`screen_524288.py`](screen_524288.py) for
$2$-group kernel orders at most $2^{15}$. No new Sylow coset types or
extension estimates enter.

At $294912=9\cdot2^{15}$ all groups are solvable. At
$491520=15\cdot2^{15}$ use the nonsolvable bound from
[`nonsolvable_524288.py`](nonsolvable_524288.py). The exact upper bounds are as follows.

| Order | Solvable bound | Nonsolvable bound |
| --- | ---: | ---: |
| 294912 | 6628904331050225096675947924427209402860127475522559985660579934482343608414546727212893595450 | 0 |
| 491520 | 166277511108489020184835840339874232956293453675192325090779137953648923844981474883400221467 | 5940120158202864848356948066321031114189889720658725802499834223528654186761058770194012307456 |

Both sums are less than $2^{312}$. The accompanying
[`odd_cofactor_524288.py`](odd_cofactor_524288.py) compares each sum with the Higman lower bound
for $g(524288)$ by exact cross multiplication. From the directory containing this file, run

```sh
python3 -B odd_cofactor_524288.py
```
