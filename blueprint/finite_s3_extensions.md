# Finite extensions with quotient \(S_3\)

Let \(N_m\) count groups of order \(3\cdot2^{m-2}\) with neither Sylow subgroup normal. For each \(19\le m\le28\), the exact recurrence below proves
\[
4096N_m < H_m \le g(2^m),
\qquad H_m=\frac{\prod_{i=0}^{m-d_0-1}(2^{\binom{d_0+1}{2}}-2^i)}
 {|\mathrm{GL}(d_0,2)|\,|\mathrm{GL}(m-d_0,2)|},\qquad d_0=\lfloor(2m-1)/3\rfloor.
\]
Here \(H_m\) is Higman's lower bound. The recurrence uses the elementary chief-factor and whole-layer constructions below. Its only seeds are abelian groups. It also uses a direct count when the Frattini subgroup has order two. Its multiplier bounds use the general tensor estimate and the rank-one commutator case. The following command checks the two bit columns of the table against `finite_s3_extensions.log`. Each upper bound is strict.

```sh
sed -n '/^```python$/,/^```$/{ /^```/d; p; }' finite_s3_extensions.md | python3 -B - | diff -u finite_s3_extensions.log -
```

| \(m\) | \(N_m<2^b\) with \(b\) equal to | Whole bits below \(H_m\) |
|---:|---:|---:|
|19|319|38|
|20|383|40|
|21|456|43|
|22|539|45|
|23|632|43|
|24|737|41|
|25|852|38|
|26|982|29|
|27|1122|23|
|28|1278|12|

## Marking the \(S_3\) extension

There are precisely three Sylow 2-subgroups. Their permutation image is transitive. The stabilizer is the Sylow 2-subgroup itself because its index equals three. If the image had order three, its stabilizer would be trivial and the Sylow 2-subgroup would equal the kernel, forcing it to be normal. Thus the image is \(S_3\), with kernel \(P=O_2(G)\) of order \(2^n\), \(n=m-3\). Schur-Zassenhaus gives an order-three lift \(c\). For any reflection lift, its conjugate of \(\langle c\rangle\) is a complement to \(P\) in the preimage of \(C_3\). Conjugacy of complements gives a reflection lift \(s\) with \(scs^{-1}=c^{-1}\). Write \(\alpha,\beta\) for their actions on \(P\) and \(y=s^2\). These data determine the extension up to isomorphism. The relations reduce each word to \(pc^is^j\), \(0\le i<3,\ 0\le j<2\), and the original group realizes the full order. The element \(y\) is fixed by both actions. [Local fixed-kernel argument](assets/s3_cofactor_three_weights.md)

Put \(d=d(P)\), \(w=n-d\), and \(V=P/\Phi(P)\). The moving part of \(\alpha\) on \(V\) has dimension \(2a>0\). Otherwise \(\alpha\) would lie in the 2-group kernel of Frattini reduction, and \(P,c,s\) would normalize \(\langle c\rangle\). Write \(f=d-2a\). Up to conjugacy in \(\operatorname{Aut}P\), rotations can be chosen in one Sylow 3-subgroup. Its image injects under Frattini reduction. A Sylow 3-subgroup of \(\mathrm{GL}(d,2)\) lies in \(C_3\wr S_b\), \(b=\lfloor d/2\rfloor\), acting on \(b\) binary planes. Indeed \(v_3(|\mathrm{GL}(d,2)|)=b+v_3(b!)\), from \(v_3(4^i-1)=1+v_3(i)\). Count elements of order dividing three in the entire wreath product. A permutation with \(t\) disjoint three-cycles has \(b!/((b-3t)!3^tt!)\) possibilities. Each cycle admits \(9\) twists with trivial cycle product. Its fixed space on six binary coordinates has dimension two, so it contributes two moving copies. At \(l=a-2t\) remaining positions choose one of the two nontrivial rotations. This proves the bound implemented by \(\mathrm{rotations}(d,a)\). The value bounds possible rotation representatives. [Moving-dimension count](assets/s3_sylow_cycle_weights.py)

On the \(f\)-dimensional fixed block the linear reflection has \(j\) Jordan blocks of size two. Its difference from the identity is square-zero. Choosing its image, its kernel and an isomorphism from the quotient by its kernel to its image gives exactly \({f\brack j}_2{f-j\brack j}_2|\mathrm{GL}(j,2)|\) possibilities. On the moving part, identified with \(\mathbb F_4^a\), every inverting involution is semilinear for the nonidentity field automorphism. Descent gives a fixed basis, so there are exactly \(|\mathrm{GL}(a,4)|/|\mathrm{GL}(a,2)|\) choices. The actual automorphism \(\beta\) need only have inner square. Its induced linear map is an involution. For a fixed rotation and one linear reflection, two inverting lifts differ by an automorphism in the kernel of Frattini reduction centralizing \(\alpha\). Its values on lifts of \(f+a\) module generators determine it by Burnside's basis theorem and commutation with \(\alpha\). This gives at most \(2^{(f+a)w}\) lifts. The common fixed subspace for \(y\) has dimension \(f-j\) modulo \(\Phi(P)\), giving at most \(2^{f-j+w}\) choices. This accounts for every factor in the seed weight. The marked data can overcount the group. The proof requires only an upper bound. [Linear and group lifts](assets/s3_cofactor_three_weights.md)

For an abelian seed of rank \(d\), the number of kernels is the number of partitions of \(n\) into \(d\) positive parts. If \(w=1\) and \(P\) is nonabelian, then \(P'=\Phi(P)=C_2\) is central. Squaring defines a quadratic form on \(V\) with nonzero alternating polar form of rank \(2r\). Its values and polar form determine the presentation of \(P\) on lifted basis elements. Split the polar form into \(r\) hyperbolic planes and its radical. On each plane there are at most two isometry types of quadratic form. A plane with a singular nonzero vector has a symplectic basis of two singular vectors, and otherwise all three nonzero vectors are nonsingular. Plane permutations leave at most \(r+1\) choices. The linear functional on the radical has at most two types. Thus \(\sum_{r=1}^{\lfloor d/2\rfloor}2(r+1)\) bounds all such kernels. The computation takes the smaller of this marked count and the extension count.

## Extending a smaller quotient

For a nonabelian kernel record \(k=\log_2|P'|\), its class \(c\), the rank \(v=d(P'/\gamma_3P)\), and \(s=n-d-k\). Select a simple \(S_3\)-submodule of the elements of order dividing two in \(\gamma_cP\). The latter is characteristic in \(P\), and \(P\) centralizes it. The simple modules are the trivial line and the two-dimensional moving module, since a reflection inverts the 3-cycle and acts by field conjugation on the moving block. Their widths are \(t=1,2\). After dividing by the chosen submodule, the group has kernel \(Q=O_2(\bar G)\), its order and derived exponents fall by \(t\), and \(d,a,j,s\) are preserved. The class drops by at most one. The first rank \(v\) is preserved when \(c\ge3\) and can drop by at most \(t\) when \(c=2\). Each quotient is counted by isomorphism class. Its map to \(S_3\) is determined up to inner automorphism because \(Q=O_2(\bar G)\) and every automorphism of \(S_3\) is inner. Thus the indicated module types suffice for each quotient. [Chief-factor construction](assets/s3_kernel_16384.md)

In the following formulas all profiles refer to \(Q\). Let \(E\) bound \(\dim H^2(Q,\mathbb F_2)\). In \(H^2(V,\mathbb F_2)=\operatorname{Sym}^2 V^*\), rotation has fixed dimension \(h_0=\binom{f+1}{2}+a^2\) and moving multiplicity \(h_1=fa+\binom{a+1}{2}\). This follows by extending scalars to \(\mathbb F_4\), on which the moving eigenspaces have multiplicity \(a\) for each of the two primitive cube roots. The reflection on the invariant quadratic space has difference of rank \(\rho=j(f-j)+\binom a2\). On the \(f\)-space split into fixed lines and exchanged pairs, and count exchanged quadratic monomials. On the \(a^2\)-space the involution exchanges the two eigenfactors, giving matrix transposition.

Inflation of these quadratics to \(H^2(Q,\mathbb F_2)\) has kernel dimension at most \(u=s+v\). The five-term sequence bounds that kernel by homomorphisms from \(\Phi(Q)\) invariant under \(Q\). Restriction to \(Q'\) costs at most \(v\) dimensions because it kills \(\gamma_3Q\). Its kernel factors through \(\Phi(Q)/Q'\), of order \(2^s\).

The cohomology spectral sequence for \(Q\to\bar G\to S_3\) bounds extension classes by the product of three terms of total degree two. Since 3 is invertible in \(\mathbb F_2\), cohomology of \(S_3\) reduces to that of \(C_2\) on the \(C_3\)-invariants. For the trivial coefficient line, the quadratic image forces a loss of at least \((2h_1+\rho-u)_+\) from the invariant part of \(H^2(Q)\). Quotienting the moving space and the image of the reflection difference on the fixed space loses at most \(u\) dimensions in total, since these two spaces are disjoint and the map is equivariant. The other terms contribute \(f-2j\) and 1. For the moving simple coefficient, its rotation invariants vanish and the middle term vanishes by semilinear descent. The last assertion follows because a semilinear involution on an \(\mathbb F_4\)-space has fixed dimension half the binary dimension, so the kernel and image of its difference coincide. The invariants of \(H^2(Q)\) tensored with this simple module have dimension half the moving binary dimension of \(H^2(Q)\), also by descent. The inflated fixed quadratic space has dimension at least \((h_0-u)_+\). These give the exponents in \(\mathrm{simple}\). [Refined inflation argument](assets/s3_kernel_65536.md) · [Brown, *Cohomology of Groups*](https://link.springer.com/book/10.1007/978-1-4684-9327-6)

For \(s\le1\), all lower central layers beyond the first have exponent two. The commutator generators in degree two have at least one input of order dividing two in the abelianization, since at most one cyclic factor there has order four. Bracketing with degree one propagates the exponent bound. More generally the layer exponents divide \(2^{1+\lfloor s/2\rfloor}\), by taking the second-largest cyclic exponent, which justifies the class-two profile restriction in the code. When \(s\le1\), one can remove the whole last layer of dimension \(t\) at once. If its fixed rotation dimension is \(F=t-2b\), its moving multiplicity is \(b\), and its reflection rank on the fixed part is \(J\), its automorphism order is
\[
|\mathrm{GL}(J,2)|\,|\mathrm{GL}(F-2J,2)|\,|\mathrm{GL}(b,2)|\,2^{J^2+2J(F-2J)}.
\]
The fixed-block matrix preserves the image and kernel of the square-zero difference and has equal diagonal matrices on image and the quotient by the kernel. Descent gives the moving factor. Filtering this layer by simple modules bounds the cohomology order by \(2^{F E_0+bE_1}\), where \(E_0,E_1\) are the exponents from \(\mathrm{simple}\). For every admissible extension, the central kernel \(L\) in \(P\to Q\) lies in \(\Phi(P)\). The five-term sequence therefore makes \(L^*\to H^2(Q,\mathbb F_2)\) injective. An automorphism of \(L\) preserving the extension class fixes this transgression under precomposition, hence is trivial. Dividing by the displayed automorphism order and rounding down bounds the number of isomorphism classes. Removing the entire last layer decreases class by exactly one. [Whole-layer count](assets/s3_whole_layers.md)

In the special terminal count \(c=2,\ s=0\), \(P'=\Phi(P)\) is central and elementary abelian of dimension \(k\). A fixed basis of \(V\) determines \(P\) from its square and commutator relations, equivalently a quotient of the universal binary quadratic module of dimension \(\binom{d+1}{2}\). On the dual of this module the \(C_3\) multiplicities are \(h_0,h_1\). Thus for the canonical linear pair the number of kernels is at most \(\sum_b {h_0\brack k-2b}_2{h_1\brack b}_4\) by counting the invariant \(k\)-dimensional dual subspaces. Every group can choose coordinates sending its pair to the canonical representative classified by \(a,j\). For fixed marked kernel and linear rotation, lifts of the rotation are conjugate in the Frattini kernel by Schur-Zassenhaus. The only remaining costs are the reflection and square lift factors above. This proves the direct alternative in the code. [Terminal quadratic count](assets/s3_whole_layers.md)

## Multiplier estimates and arithmetic

For abelian \(Q\) the universal coefficient sequence gives \(E=\binom{d+1}{2}\). For other \(Q\), put \(\delta=d(Q/Z(Q))\). The Ellis-Wiegold inequality divides the product of the abelianization multiplier and the tensor factors by \(|Q'|\) and the sizes of the Jacobi images. The universal coefficient sequence adds \(d\) to the base-two exponent. If \(a_i\) counts the abelianization factors of order at least \(2^i\), then \(a_1=d\), \(\sum_{i>1}a_i=s\) and the abelianization multiplier has log order \(\sum_i\binom{a_i}{2}\). Both bounds in \(\mathrm{multiplier}\) follow. The tensor factors have total log order at most \(k\delta\). For \(c=2\), summing the products of the corresponding cyclic heights also gives \(v\delta+s(k-v)\). The rank of the first Jacobi image is at least \(\binom{\delta}{3}-\binom r3-\binom t2\), where \(\binom{\delta}{2}-v=\binom r2+t,\ 0\le t<r\), by Kalithasan, Mavely and Thomas. The higher images have log order at least \((\delta-i)_+\), by Rai's independent-coordinate argument. Taking the maximum over feasible \(\delta\) proves the general estimate. [Kalithasan, Mavely and Thomas, Proposition 2.8](https://arxiv.org/html/2309.02793v6#S2) · [Rai, Proposition 2.1 and proof of Theorem 1.1](https://arxiv.org/html/2301.09101#S2) · [Tensor simplification](assets/order_24576.md)

One additional estimate suffices. If \(s\le1,\ c\ge3,\ v=1\), let \(W=(Q/Z(Q))^{ab}/2\) and consider the induced form \(\omega:\Lambda^2 W\to L_2=\mathbb F_2\). If \(\omega\) had rank at least four, every \(z\) would admit \(x,y\) orthogonal to \(z\) with \(\omega(x,y)=1\). Jacobi would imply \([L_2,z]=0\) for every \(z\), contradicting \(L_3\ne0\). Hence \(\omega\) has rank two. Each element of its radical in \(W\) commutes with the lower central graded ring by Jacobi and generation in degree one. In each higher Jacobi map \(\Psi_i\), placing a radical argument last leaves the tensor of the preceding simple commutator with that argument. Consequently its image contains \(L_i\otimes\operatorname{rad}\omega\). All \(L_i,\ i\ge2\), are elementary abelian here, so their tensor log orders after dividing by these images sum to at most \(2k\). After dividing by \(|Q'|=2^k\) this gives \(E\le\binom{d+1}{2}+k\). The same argument applies when the abelianization has one order-four factor, since every tensor with \(L_i\) and every bracket of weight at least two factors through reduction modulo two in each degree-one slot. [Rank-one multiplier argument](assets/radical_tensor_32768.md)

The following standalone Python 3 code reproduces all ten rows. The integer comparison with \(4096N_m\) is part of the computation.

```python
from functools import cache
from math import comb, factorial, prod

@cache
def gl(d, q=2):
    return prod(q**d-q**i for i in range(d))

@cache
def gauss(d, k, q=2):
    if not 0 <= k <= d:
        return 0
    return prod(q**d-q**i for i in range(k)) // gl(k, q)

@cache
def partitions(n, d, low=1):
    if d == 0:
        return int(n == 0)
    return sum(partitions(n-i, d-1, i) for i in range(low,n//d+1))

@cache
def rotations(d, a):
    b = d//2
    total = 0
    for t in range(b//3+1):
        rest, l = b-3*t, a-2*t
        if 0 <= l <= rest:
            cycles = factorial(b)//(factorial(rest)*3**t*factorial(t))
            total += cycles*9**t*comb(rest,l)*2**l
    return total

def rank_inverters(f, j):
    return gauss(f,j)*gauss(f-j,j)*gl(j)

@cache
def profiles(n,d,k):
    if not 0 <= k <= n-d:
        return ()
    if k == 0:
        return ((1,0),)
    s = n-d-k
    return tuple((c,v) for c in range(2,k+2)
                 for v in range(1,min(k-c+2,comb(d,2))+1)
                 if c != 2 or k <= (1+s//2)*v)

@cache
def multiplier(n,d,k,c,v):
    D = comb(d+1,2)
    if k == 0:
        return D
    s = n-d-k
    abelian = min((d-1)*(n-k)//2, comb(d,2)+comb(s,2))
    bounds = []
    for delta in range(2,d+1):
        gap = comb(delta,2)-v
        if gap < 0:
            continue
        r = max(i for i in range(1,delta+1) if comb(i,2) <= gap)
        t = gap-comb(r,2)
        jacobi = comb(delta,3)-comb(r,3)-comb(t,2)
        higher = sum(max(0,delta-i) for i in range(3,c+1))
        tensor = k*delta
        if c == 2:
            tensor = min(tensor, v*delta+s*(k-v))
        bounds.append(abelian+tensor-k+d-jacobi-higher)
    E = max(bounds)
    if s <= 1 and c >= 3 and v == 1:
        E = min(E,D+k)
    return E

@cache
def simple(n,d,a,j,k,c,v):
    f = d-2*a
    h0 = comb(f+1,2)+a*a
    h1 = f*a+comb(a+1,2)
    rho = j*(f-j)+comb(a,2)
    loss = n-d-k+v
    E = multiplier(n,d,k,c,v)
    return (max(0,E-max(0,2*h1+rho-loss))+f-2*j+1,
            max(0,E-max(0,h0-loss))//2)

@cache
def whole(t, e0, e1):
    total = 0
    for b in range(t//2+1):
        f = t-2*b
        for j in range(f//2+1):
            l = f-2*j
            aut = gl(j)*gl(l)*gl(b)*2**(j*j+2*j*l)
            total += 2**(f*e0+b*e1)//aut
    return total

@cache
def count(n,d,a,j,k,c,v):
    f, w, s = d-2*a, n-d, n-d-k
    if k == 0:
        block = rank_inverters(f,j)*(gl(a,4)//gl(a))
        return partitions(n,d)*rotations(d,a)*block*2**((f+a+1)*w+f-j)
    chief = 0
    for t in (1,2):
        for old_c,old_v in profiles(n-t,d,k-t):
            if 0 <= c-old_c <= 1 and 0 <= v-old_v <= (t if c==2 else 0):
                old = (n-t,d,a,j,k-t,old_c,old_v)
                chief += count(*old)*2**simple(*old)[t-1]
    if w == 1:
        groups = sum(2*(r+1) for r in range(1,d//2+1))
        block = rank_inverters(f,j)*(gl(a,4)//gl(a))
        marked = rotations(d,a)*block*2**((f+a+1)*w+f-j)
        chief = min(chief,groups*marked)
    if s > 1:
        return chief
    if c == 2 and s == 0:
        h0, h1 = comb(f+1,2)+a*a, f*a+comb(a+1,2)
        kernels = sum(gauss(h0,k-2*b)*gauss(h1,b,4) for b in range(k//2+1))
        return min(chief,kernels*2**((f+a+1)*k+f-j))
    total = 0
    for t in range(1,k+1):
        old_c,old_v = c-1, (v if c>2 else 0)
        if (old_c,old_v) in profiles(n-t,d,k-t):
            old = (n-t,d,a,j,k-t,old_c,old_v)
            total += count(*old)*whole(t,*simple(*old))
    return min(chief,total)

for m in range(19,29):
    n = m-3
    N = sum(count(n,d,a,j,k,c,v) for d in range(2,n+1)
            for a in range(1,d//2+1) for j in range((d-2*a)//2+1)
            for k in range(n-d+1) for c,v in profiles(n,d,k))
    d = (2*m-1)//3
    w = m-d
    num = prod(2**comb(d+1,2)-2**i for i in range(w))
    den = gl(d)*gl(w)
    gain = (num//(den*N)).bit_length()-1
    assert 4096*N*den < num
    print(m, N.bit_length(), gain, flush=True)
```
