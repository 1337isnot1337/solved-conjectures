# Exact quaternion endpoint of a constructed perpendicular

In the principal Salem packet, fix an integral parameter $`k`$ of LR2. Put $`y=\lambda-\lambda^{-1}`$, $`\delta=y^2`$, $`c=1+\delta k`$, $`w=1+2\delta k`$ and $`\nu=kc`$. Thus $`w_0>1`$ and $`|w_\sigma|<1`$ at the other real places. Let $`M`$ be the target's quaternion lattice, and choose $`b\in M`$ of reduced norm $`\nu`$. Pull the incoming quaternion complement back to the same rational quaternion space by the boost described below. Its lattice $`M'`$ is given at **every** finite prime by
```math
         M'_v=
         \begin{cases}
             M_v,&v\nmid(c),
             \\r_b(M_v),&v\mid(c),
         \end{cases}
 \qquad r_b(z)=z-\frac{B_M(b,z)}{\nu}\,b .                           \tag{EP1}
```
Here $`B_M`$ is the full quaternion norm polar form. This determines both endpoint lattices of each constructed perpendicular, including at primes above two. [Embedding and marked endpoint LR2](realized-rank-one-perpendiculars.md#completing-a-binary-embedding-to-a-marked-record).

## Pulling the complement back

In the rational quadratic space $`E\perp B`$ let $`g`$ fix $`1_E`$ and the quaternion hyperplane orthogonal to $`b`$. On the span of $`y,b`$ set
```math
          g(y)=w y+2\delta b,\qquad g(b)=2\nu y+wb.
```
Their norms are $`-\delta,\nu`$ and their pairing vanishes. The identity $`w^2-4\delta\nu=1`$ proves that $`g`$ is an isometry of determinant one, preserving the primary time orientation since $`w_0>1`$. Its restriction to $`E`$ is LR2. The lattice $`M'`$ consists exactly of those rational quaternion vectors $`z`$ for which $`g(z)`$ belongs to the integral target. On quaternion vectors this gives
```math
 \begin{aligned}
 g(z)&=\left(yB_M(b,z),
       z+\frac{\delta}{c}\,B_M(b,z)b\right)
     \\&=\left(yB_M(b,z),
       r_b(z)+\frac{1}{k}\,B_M(b,z)b\right).
 \end{aligned}
```
Indeed $`(w-1)/(2\nu)=\delta/c`$ and $`\delta/c+1/\nu=1/k`$. If $`c`$ is a unit locally, the first expression is integral for $`z\in M_v`$. If $`v\mid(c)`$ then $`k`$ is a unit because $`c-\delta k=1`$. For $`z=r_b(m)`$ with $`m\in M_v`$, the second expression is integral since $`B_M(b,r_b(m))=-B_M(b,m)`$. This proves each inclusion in EP1. The pulled-back complement is polar-integral, and the included quaternion lattice in each case is unimodular. The complement is therefore contained in that same lattice's dual, proving equality. This argument also applies to the full polar form at dyadic places.

At a finite place write the lattice as $`M_v=xR_v h^{-1}`$ with $`N_B(x)=N_B(h)`$ and $`R_v`$ the integral matrix order. Quaternion conjugation stabilizes $`R_v`$. The identity $`r_b(z)=-b\bar z b/\nu`$ gives
```math
                    r_b(M_v)=(bh) R_v(\bar b x)^{-1}.                \tag{EP2}
```
The minus sign preserves the lattice. Thus the two local homothety classes change from $`([x],[h])`$ to $`([bh],[\bar b x])`$ at a prime dividing $`c`$. Here $`[x]`$ denotes the vertex of the matrix tree represented by $`xO_v^2`$. The determinant parities of both vertices change by $`v(\nu)\bmod 2`$, equal to $`v(c)\bmod 2`$ at these primes. Applying the formula twice gives the pair $`(\nu x,\nu h)`$ and preserves the original lattice. This description records which local right and left orders occur at the incoming endpoint.

## When the boost gives a self-return

For a finite prime let $`j_v`$ be the largest nonnegative integer with $`b\in\mathfrak p_v^{j_v}M_v`$. Then $`r_b(M_v)=M_v`$ if and only if $`v(\nu)=2j_v`$. Indeed write $`b=\pi^{j_v}b_1`$ with $`b_1`$ primitive. Its pairing with the unimodular $`M_v`$ generates $`O_v`$. The reflection in $`b_1`$ is integral exactly when its norm is a unit. If the norm has positive valuation, a vector pairing to a unit with $`b_1`$ has nonintegral reflection. Thus EP1 yields the exact criterion
```math
             M'=M\quad\Longleftrightarrow\quad
             v(c)=2j_v \text{ for every }v\mid(c).                    \tag{EP3}
```
In this case $`g`$ preserves the full target lattice. Its binary image and quaternion complement give the full integral orthogonal splitting by LR2. With the full lattice stabilizer marking, $`g`$ carries the target axis to a distinct lift of **the same marked geodesic** at height $`w_0`$. EP3 tests this specific boost. Proper isometry of the endpoint lattices can give further self-returns.

If $`(c)=J^2`$ is a square ideal, EP3 holds for precisely the representations of $`\nu`$ by vectors in $`JM`$. At $`v\mid c`$ their content is forced to have valuation exactly $`v(c)/2`$ because $`v(\nu)=v(c)`$. The exact genus mean of their number is
```math
        \frac{(4\pi^2)^d}{D^{3/2}\zeta_F(2)}\,\sigma_1((k)).
```
Indeed the norm ideal after imposing $`J`$ is $`(\nu)J^{-2}=(k)`$. The exact-norm Brandt correspondence with this ideal constraint bounds the ordinary probability that a record has **no self-return at this prescribed height** by
```math
   \min\left(1,\ \frac{D^{3/2}\zeta_F(2)}{(4\pi^2)^d}
                      3^{4d}\frac{\tau_F((k))^2}{N(k)}\right).
```
This is BM5 using the uniform unit-stabilizer bound and the local central rescaling for a prescribed ideal. Here $`N(k)`$ denotes the absolute ideal norm. The condition on $`(c)`$ is explicit and can be tested without enumerating the genus. Bounding the total contribution of the other endpoint classes remains open. [Genus mean with ideal content IS9](first-perpendicular-return-in-the-icosian-model.md). [Exact-content Brandt bound](short-perpendiculars-from-one-interior-trace.md#a-quadratic-seed-from-an-actual-perpendicular).

## A change of local lattice on the icosian example

Take the quartic Salem example with $`\phi=(1+\sqrt5)/2`$, $`t=1+\phi`$ and $`\delta=3\phi-2`$. With $`k=\phi^4=3\phi+2`$, the complementary factor is $`c=3\phi^4`$ and $`w=6\phi^4-1`$. At the other embedding $`0<3(\phi')^4<1`$, so LR2 applies. The one-class icosian genus represents $`\nu=3\phi^8`$ because its one-vector mean IS9 is positive. The prime three is inert since $`X^2-X-1`$ is irreducible modulo three. Thus $`(c)=(3)`$ has valuation one there. EP3 proves that every such vector changes the actual pulled-back local lattice at three, while EP1 fixes it at all other primes. The marked packet has only one geometric record, so these perpendiculars still return to the same closed geodesic. This example distinguishes equality of the embedded lattices from equality of their marked records. [Quartic field and its single record](first-perpendicular-return-in-the-icosian-model.md#field-and-geometric-record).
