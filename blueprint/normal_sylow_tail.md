# The low-rank normal Sylow case for odd part three

For a fixed $n\ge265$, consider the groups of order $3\cdot2^n$ in the normal Sylow cases whose Sylow 2-subgroup is strictly nonsaturated and has Frattini rank $d\le n/2$. Their combined count is at most $2^{-n}g(2^{n+2})$. This is the low-rank normal Sylow term in the [cofactor-three tail bound](assets/cofactor_three_cutoff_320.md).

Put $x=d/n$ and $J(k)=2k^3/27-4k^2/9+2k/9-2$. The low-rank presentation bound gives a cubic term at most $(2/27-5/432)n^3$. The map error is at most $(4x-2x^2)n^2+16n$. The lifts cost at most $9(1-x)^2 n^2/16$ and the power arrays cost at most $(1-x^2)n^2/2$. The allowance for all recorded data is at most $\mu n^2$, where $\mu=26846/351125<1/12$ for $n\ge265$. These estimates include the sum over ranks and presentations. [Low-rank count and its data allowance](assets/low_rank_strict_nonsaturation.md)

On $0\le x\le1/2$ the respective quadratic coefficients are at most $3/2$, $9/16$, and $1/2$. The action count contributes at most $n+1$ further bits. Thus the logarithm of the contribution is bounded by
$$
E(n)=\left(\frac{2}{27}-\frac{5}{432}\right)n^3+
\left(\frac{41}{16}+\frac{1}{12}\right)n^2+17n+1 .
$$
The action bound follows by adding the bound $2^d$ for actions on the normal subgroup of order three to the bound $(15/4)^{\lfloor d/2\rfloor}\le 2^d$ for actions on the normal Sylow 2-subgroup. Counting groups with both subgroups normal twice still gives an upper bound. [Action count](assets/order_three_sylow_action.md) · [Normal Sylow cases](assets/cofactor_three_cutoff_320.md)

Expanding $J(n+2)$ gives
$$
\frac{J(n+2)-n-E(n)}{n^2}
=\frac{5n}{432}-\frac{41}{16}-\frac1{12}
-\frac{56}{3n}-\frac{101}{27n^2}.
$$
The right side increases for positive $n$. At $265$ it is $197081/561800>1/3$. Hence $E(n)<J(n+2)-n$ on the entire range. The Higman lower bound $g(2^{n+2})\ge2^{J(n+2)}$ gives the claim.
