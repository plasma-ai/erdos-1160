# Odd part three in the exponent-27 comparison

The only order with odd part three in $(2^{26},2^{27})$ is
$3\cdot2^{25}$. Its number of groups is below one thirty-second of
the Higman lower bound with parameters $(17,10)$. The
[integer computation](cofactor_three_m27.py) checks the comparison exactly.

When neither Sylow subgroup is normal, the action on the three Sylow
2-subgroups gives an $S_3$ quotient. The
[whole-layer count](s3_whole_layers.md) applies to the kernel of
order $2^{24}$.
For the normal Sylow cases use weight $2^d+|\mathrm{GL}(d,2)|_3$ per
rank-$d$ Sylow 2-subgroup, as in the
[exponent-26 calculation](cofactor_three_m26.md).

The [low-rank calculation](normal_low_ranks_m27.md) covers ranks one
through nine. The calculations for [rank fourteen](normal_rank_fourteen_m27.md)
and [ranks fifteen through twenty-five](normal_high_rank_m27.md) give
bounds of $2^{-13}$ and $2^{-26}$ times the Higman lower bound,
respectively. The rank-specific recurrences also cover
[ranks twelve and thirteen](normal_rank_thirteen_m27.md).

## Ranks ten and eleven

Use the same types of quotients as in the exponent-26 proof, with
the target exponent raised from 24 to 25. Groups whose abelianization
has excess one use the whole-layer recurrence. For abelianization
with higher excess use single central steps, including the previous
caps for first rank one and excess two. The seed $(d+10,8,3,2)$
uses the direct count for excess two and first rank two.

For elementary abelianization, stop the chain at its last class-three
group if one occurs at exponent at least $d+10$. From each such group,
the first nonempty grouped lift has class four. Otherwise, start at
the order-$2^{d+10}$ seed, and allow the first grouped lift to preserve
class. Each block is a central elementary abelian extension in the
derived subgroup and is bounded by a Gaussian subspace count.

The class-three seed with derived exponent ten and first rank four
uses the exact rank-two pivot neighbor count in
[`normal_rank_actions_m27.py`](normal_rank_actions_m27.py). A rank-two
linear map from $\mathbb F_2^4$ to $\mathbb F_2^6$ is equivalent to the
map with columns $(e_1,e_2,0,0)$ under independent changes of basis.
An action subspace containing that pivot can use only maps whose
rank and whose rank after adding the pivot are both at most two.
The exact enumeration gives 9,736 such maps. It counts the zero map,
maps with image a line, and maps with image a plane. For each plane,
the three nonzero vectors have a unique increasing ordering, which
fixes the image representative. The other steps in the
[rectangular action count](class_three_rank_action_m26.md) are
unchanged.

The ordinary pool separates the class-four seed with derived
exponent ten and first rank four. Its [rank-two action refinement](normal_rank_actions_m27.md)
uses commuting rank-two differences with nonzero product, giving a
four-dimensional regular block. The square-zero counts over the
lower central flag bound the actions with higher maximum rank.
The remaining order-$2^{d+10}$ seed pool uses the refined Frattini-1024
count from exponent 26 times the maximum lift count over the profiles
in the pool. The [middle-rank computation](normal_middle_ranks_m27.py) gives
weighted exponents below $1131.260$ and $1137.082$ for ranks ten and
eleven, respectively.

Run the combined computation from the directory containing this file.

~~~sh
python3 -B cofactor_three_m27.py
~~~
