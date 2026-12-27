# Weak Lefschetz from the last increases of the Hilbert function

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026 · [Issue 3223](https://github.com/1337isnot1337/solved-conjectures/issues/3223)

**Earlier work.** The theorem below was already public when we wrote this proof. It is contained in aadrianvv’s files [SMALL-RISE](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/codimension-three-lefschetz/SMALL-RISE.md), [EVEN-CENTER](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/codimension-three-lefschetz/EVEN-CENTER.md) and [SPERNER](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/codimension-three-lefschetz/SPERNER.md), committed on 14 December 2026. The criterion for compressed algebras is in [GENERATOR-COUNTS](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/codimension-three-lefschetz/GENERATOR-COUNTS.md). Our proof was written independently on 27 December 2026 and uses the same plan. The credit for the statements belongs to the earlier files.

**Partial result.** These are sufficient conditions in arbitrary socle degree. They leave [Migliore and Zanello, Question 3.8](https://arxiv.org/pdf/0803.3413#page=10) open. We extend the [compressed syzygy argument](https://github.com/1337isnot1337/solved-conjectures/blob/741ef20eb7143a4d05cf37d23fbdd9c245ce9b0c/research/ternary-weak-lefschetz/LINEAR-SYZYGIES.md) to nonuniform generator degrees. The even-degree argument also uses a strict decrease in a binary quotient.

Let $`A=S/I`$ be a standard graded Artinian Gorenstein algebra over a field of characteristic zero, $`S=\mathbf k[x_0,x_1,x_2]`$. Let $`e\ge2`$ be the socle degree, $`m=\lfloor e/2\rfloor`$, $`h_i=\dim A_i`$ and $`g_i=h_i-h_{i-1}`$ with $`h_{-1}=0`$. Write $`\nu_i`$ for the number of minimal generators of $`I`$ of degree $`i`$.

**Theorem.** Each of the following conditions implies the weak Lefschetz property.

* For $`e=2m+1`$ it suffices that $`g_m-\nu_{m+2}\le 2`$. In particular $`g_m\le3`$ suffices.
* For $`e=2m`$ it suffices that $`g_m\le1`$ or $`g_{m-1}\le4`$.

Consequently, for any failure the Sperner number $`h_m`$ satisfies
```math
  h_m\ge
  \begin{cases}
      4m-2 & (e=2m+1),
      \\ 5m-8 & (e=2m).
  \end{cases}                                                      \tag{1}
```

[Ragusa and Zappalà, Theorem 2.5](https://arxiv.org/pdf/1112.1498#page=6) prove weak Lefschetz under a maximal generator count. Pullagurla uses a rank-two reduction at socle degree seven in [§3.2](https://zenodo.org/records/24908681/files/wlp-codim3-gorenstein-socle8.pdf#page=5). His [Theorem 4](https://zenodo.org/records/24908681/files/wlp-codim3-gorenstein-socle8.pdf#page=3) covers the odd case $`g_{m-1}=g_m=2`$, and [Lemma 3.4](https://zenodo.org/records/24908681/files/wlp-codim3-gorenstein-socle8.pdf#page=16) includes the strict decrease used below. Here the projection of the relations gives a uniform regularity estimate and allows arbitrary previous differences in the odd case. We use the [Grauert–Mülich theorem in the form recalled by Brenner and Kaid](https://arxiv.org/pdf/math/0604406#page=2).

For example the two socle-degree-nine Hilbert functions with maximum twelve singled out on [page 22 of that preprint](https://zenodo.org/records/24908681/files/wlp-codim3-gorenstein-socle8.pdf#page=22) have $`g_4=3`$ and $`g_4=2`$. Its remaining socle-degree-ten example with maximum fourteen has $`g_5=1`$. The theorem applies to all three.

## 1. The resolution at the middle

We may work over an algebraic closure, since the desired generic ranks descend by nonvanishing of minors. Set
```math
    D=m+1,\qquad c=D+1,\qquad \epsilon=2c-(e+3)\in\{0,1\}.
```
Thus $`\epsilon`$ is zero for odd $`e`$. It suffices to prove that a general linear form $`L`$ maps $`A_{D-1}`$ onto $`A_D`$. Surjectivity persists in later degrees by generation, and duality gives the earlier injections.

The degree-$`D`$ forms of $`I`$ have no common factor of positive degree. In fact
```math
       \dim I_D-\dim I_{D-1}=D+1-(h_D-h_{D-1})\ge D+1,
```
by symmetry and unimodality. If $`C`$ of degree $`a\ge1`$ divided all of $`I_D`$ it would also divide $`I_{D-1}`$. The same difference would then be at most $`D-a+1`$, using $`S/(I:C)`$ in degree $`D-a`$. To see this, either $`C\in I`$ or this quotient is Gorenstein of socle degree $`e-a`$ by the pairing after multiplication by $`C`$. Its Hilbert function does not decrease at $`D-a`$ since $`2(D-a)\le e-a+1`$. Here we use [Stanley's theorem, as proved by Zanello, Theorem 4](https://arxiv.org/pdf/math/0411231#page=4). In embedding dimension at most two the same assertion follows from binary Hilbert function growth and symmetry.

Write the minimal generator degrees as $`c-a_i`$ for $`1\le i\le p`$ with $`a_1\ge\dots\ge a_p>0`$, and $`c-b_j`$ for $`1\le j\le s`$ with $`b_j\le0`$. Put $`r=p-s-1`$. The [height-three Gorenstein resolution](https://arxiv.org/pdf/1112.1498#page=2) has an odd number $`p+s`$ of generators and complementary first syzygy degrees, summing in each pair to $`e+3`$. Hence $`r`$ is even. The last shift is $`e+3`$ by the socle. Write
```math
    P=\bigoplus_i\mathcal O(a_i),\qquad
    T=\bigoplus_j\mathcal O(\epsilon-b_j).
```
Upon sheafifying on the plane and twisting by $`c`$, the resolution is locally split exact with middle differential
```math
 P^\vee(\epsilon)\oplus T
  \xrightarrow{\ \begin{pmatrix} Q&R\\ U&0 \end{pmatrix}\ }
 P\oplus T^\vee(\epsilon).
                                                                    \tag{2}
```
Indeed the lower-right entries have degrees $`b_i+b_j-\epsilon\le0`$, so vanish by minimality. The last column generating the kernel in (2) is a minimal generating list for $`I`$, by self-duality of the resolution. The forms in the first $`p`$ positions generate the same ideal as all the generators of degrees at most $`D`$.

Let $`Z`$ be the base scheme of the generators of degrees at most $`D`$. It is finite by the common factor argument. At each point off $`Z`$ the first $`p`$ entries of the kernel column cannot vanish simultaneously. Hence $`R:T\to P`$ has rank $`s`$ there. Its image lies in the kernel of the row of generators $`P\to\mathcal I_Z(c)`$, so $`r\ge0`$. All maximal minors of $`R`$ vanish scheme-theoretically on $`Z`$ when $`s>0`$. Locally at a point of $`Z`$ at least one of the last $`s`$ entries of the kernel column is a unit. Modulo the ideal of $`Z`$ those entries give a relation on the columns of $`R`$ with a unit coefficient. If $`s=0`$, $`Z`$ is empty.

Taking the first derivative at $`1`$ of the Hilbert numerator with denominator $`(1-z)^3`$ gives twice the sum of the generator degrees equal to $`(p+s-1)(e+3)`$. Therefore
```math
              \deg P-\deg T=c+\epsilon r/2.                         \tag{3}
```
Here degree means the first Chern number on a line. Also the sum of the numerator coefficients through degree $`D`$ is $`h_D-2h_{D-1}+h_{D-2}`$. It is $`1-p`$ plus the number of generators of degree at least $`e+3-D`$, by the complementary shifts. Substituting gives
```math
               r=\begin{cases}
                    g_m-\nu_{m+2} & (e=2m+1),
                    \\ 2g_m & (e=2m).
                  \end{cases}                                      \tag{4}
```

## 2. Regularity of the base scheme

We claim
```math
                 H^1(\mathcal I_Z(c-2-\epsilon))=0.                 \tag{5}
```
Assume $`s>0`$. Write $`P=P_0\oplus P_1`$ where $`P_0`$ consists of the first $`s+1`$ summands. Project $`P\to P_0`$ by $`(x,y)\mapsto x+Hy`$ for a general bundle map $`H:P_1\to P_0`$. Call the composite with $`R`$ the matrix $`R_0`$. It has full column rank off a finite set.

Indeed, at any fixed point off $`Z`$ all linear maps between the two fibres of $`P_1,P_0`$ are realized by $`H`$, by the order of the twists. Let $`W`$ be the $`s`$-dimensional image of $`R`$ there. Write $`l=\dim(W\cap P_0)`$ in that fibre. The projected map is fixed and injective on this intersection. On the remaining $`s-l`$ independent directions of $`W`$ its values modulo the intersection range freely in a space of dimension $`s+1-l`$. Rank loss has codimension two or is impossible. Incidence over the plane now gives the assertion for general $`H`$.

The maximal minors of $`R_0`$ cut out a finite scheme $`Y`$ containing $`Z`$. Let $`a=\deg P_0-\deg T`$. The signed minors give an exact sequence
```math
          0\longrightarrow T(-a)\xrightarrow{R_0}P_0(-a)
             \longrightarrow\mathcal I_Y\longrightarrow0.
```
Indeed the minor omitting row $`i`$ has degree $`a-a_i`$. Every polynomial relation among these minors is a column combination over the fraction field. Its unique coefficients are regular at every prime of height one by an invertible minor, hence polynomial. This proves exactness at the middle term.

By (3) we have $`a=c+\epsilon r/2-\deg P_1\le c`$ since $`P_1`$ has $`r`$ summands of positive degree. After twisting by $`c-2-\epsilon`$ every summand of the first term has degree $`c-2-a-b_j\ge-2`$. Cohomology of line bundles gives $`H^1(\mathcal I_Y(c-2-\epsilon))=0`$. As $`\mathcal I_Z/\mathcal I_Y`$ has finite support, this proves (5).

## 3. A bundle of rank at most two

Let $`K`$ and $`F`$ be defined by
```math
     0\longrightarrow K\longrightarrow P\longrightarrow\mathcal I_Z(c)
                       \longrightarrow0,
         \qquad F=\ker(K^\vee\to T^\vee),
```
with the last map dual to $`R:T\to K`$. Both kernels are locally free. Over a regular local ring of dimension two the kernel of a map from a free module to a torsion-free module is free, by the depth lemma and Auslander–Buchsbaum. We have $`\mathop{\mathrm{rank}}F=r`$ and $`\deg F=-\epsilon r/2`$ by (3) on a line avoiding $`Z`$.

Twist the first sequence by $`-2-\epsilon`$. The degrees $`a_i-2-\epsilon`$ are at least $`-2`$, so (5) gives $`H^2(K(-2-\epsilon))=0`$. By Serre duality this means $`H^0(K^\vee(\epsilon-1))=0`$, hence
```math
                         H^0(F(\epsilon-1))=0 .                      \tag{6}
```
Suppose now $`r\le2`$. In rank two, (6) gives semistability for either value of $`\epsilon`$. A destabilizing rank-one subsheaf gives a map $`\mathcal O(t)\to F`$ upon taking double duals, with $`t\ge1-\epsilon`$, contradicting (6). By Grauert–Mülich the two degrees in the generic splitting differ by at most one. Thus they are $`(0,0)`$ in the odd case and $`(0,-1)`$ in the even case.

On a general line $`B`$ disjoint from $`Z`$ we have
```math
          0\longrightarrow T|_B\longrightarrow K|_B
                  \longrightarrow(F|_B)^\vee\longrightarrow0.
```
In ranks zero and two this gives $`H^1(K|_B(-1))=0`$. Consequently $`H^0(P|_B(-1))`$ maps onto $`H^0(\mathcal O_B(D))`$. These are exactly the restrictions of the generators multiplied by all binary forms of the required degrees. Thus $`I_D`$ restricts onto all forms of degree $`D`$ on $`B`$. This proves weak Lefschetz whenever $`r\le2`$, including the odd case $`g_m\le3`$ by parity and (4).

## 4. Passing from even degree to an odd polar

Let $`e=2m`$. Assume weak Lefschetz fails. Fix a general form $`L`$, and write $`b_i=\dim(A/LA)_i`$. By the perfect pairing,
```math
         k_i:=\dim(0:_A L)_i=b_{2m-i}.
```
Thus $`k_{m-1}=b_{m+1}>0`$. We claim $`k_{m-1}>k_{m-2}`$, setting $`k_{-1}=0`$.

In fact the image $`J`$ of $`I_{m+1}`$ on the line has no common factor, by finiteness of the base scheme. It is nonzero and proper in the binary forms of degree $`m+1`$. Its two linear multiples span at least $`\dim J+2`$ dimensions. To see this, every nonzero binary space $`W`$ grows by at least one under multiplication by the variables, by taking leading terms. If it grows by just one, put $`W'=\{f:xf,yf\in W\}`$. The relation between the two variables gives $`\dim W'=\dim W-1`$. For $`\dim W\ge2`$ its linear multiples thus fill $`W`$, and induction from dimension one shows $`W`$ is a common factor times a full binary space. This is impossible for $`J`$. Therefore $`b_{m+2}<b_{m+1}`$, as claimed.

Let $`A'=S/(I:L)`$, Gorenstein of socle degree $`2m-1`$. Its last increase up to the middle is
```math
              \dim A'_{m-1}-\dim A'_{m-2}
                 =g_{m-1}-(k_{m-1}-k_{m-2}).
```
If $`g_{m-1}\le4`$, this is at most three. Hence $`A'`$ has weak Lefschetz by the odd case, also immediate for socle degree one. Choose three independent such $`L`$ and one general form $`M`$ Lefschetz for all three polars. If $`Mu=0`$ in $`A`$ for $`u\in A_{m-1}`$, injectivity in the three polars gives $`Lu=0`$ in $`A`$ for all three $`L`$. Thus $`u=0`$ by the socle condition. This proves weak Lefschetz for $`A`$ by duality, a contradiction.

Finally $`g_0,\ldots,g_m`$ is an initial segment of a Hilbert function in at most two variables by Stanley's theorem. An entry of size at least $`b`$ forces the earlier entries in degrees $`i`$ to be at least $`\min(i+1,b)`$ by binary growth. For a failure in odd degree $`g_m\ge4`$, giving $`h_m\ge4m-2`$. In even degree $`g_{m-1}\ge5`$ and $`g_m\ge2`$, giving $`h_m\ge5m-8`$. This proves (1). $`\square`$
