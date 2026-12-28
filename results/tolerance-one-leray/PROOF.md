# Leray numbers of 1-tolerance complexes

Kim and Lew conjectured a bound for the Leray number of the tolerance complex $`T_t(K)`$ of a $`d`$-Leray complex $`K`$ (Conjecture 1.3 of [KL]). They singled out the case $`t=1`$, already for the smaller class of $`d`$-collapsible complexes (Conjecture 5.2 of [KL] and the remark after it). Selvaraja reduced that case to a question on intersections of links (Question 6.2 of [S]). This note answers Question 6.2 positively and proves the conjecture for $`t=1`$, for every $`d`$, every $`d`$-Leray complex and every field. Both bounds are attained.

## 1. Statements

Fix a field $`k`$. All sets are finite. A simplicial complex on $`V`$ is a family of subsets of $`V`$ closed under taking subsets. It may be void, and points of $`V`$ need not be vertices. For $`W\subseteq V`$ write $`X[W]=\{\sigma\in X:\sigma\subseteq W\}`$. The complex $`X`$ is $`d`$-Leray if $`\tilde H_i(X[W];k)=0`$ for all $`W\subseteq V`$ and $`i\ge d`$, and $`L(X)`$ is the least such $`d\ge 0`$. The $`t`$-tolerance complex on the ground set $`V`$ is

```math
T_t(K)=\{\sigma\subseteq V:\ |\sigma\setminus\eta|\le t\text{ for some }\eta\in K,\ \eta\subseteq\sigma\}.
```

**Theorem 1 (answer to Question 6.2 of [S]).** Let $`\Lambda`$ be an $`e`$-Leray complex on $`T\sqcup U`$ with $`|T|=r\ge 1`$ and $`T\notin\Lambda`$, and let

```math
R=\{F\subseteq U:\ F\cup(T\setminus v)\in\Lambda\text{ for every }v\in T\}.
```

If $`R`$ is not void, then $`r\le e+1`$ and $`L(R)\le r(e+1-r)`$.

**Theorem 2 (Conjecture 1.3 of [KL] for $`t=1`$).** If $`K`$ is $`d`$-Leray, then

```math
L(T_1(K))\ \le\ \left\lfloor\frac{(d+3)^2}{4}\right\rfloor-1 .
```

The Erdős–Gallai number in the conjecture is $`\eta(d+1,2)=\lfloor (d+3)^2/4\rfloor`$ (see [KL]), so this is the conjectured bound. Every $`d`$-collapsible complex is $`d`$-Leray (Wegner), so Theorem 2 contains the case $`t=1`$ of Conjecture 5.2 of [KL].

**Theorem 3 (both bounds are attained).** For all $`1\le r\le d+1`$ there is a $`d`$-Leray complex $`K`$ on $`r(d+3-r)`$ points for which $`T_1(K)`$ is the boundary of the full simplex, and a set $`T\notin K`$ of $`r`$ points for which the complex $`R`$ of Theorem 1 (with $`\Lambda=K`$, $`e=d`$) has $`L(R)=r(d+1-r)`$.

With $`r=\lfloor (d+3)/2\rfloor`$ the first part shows that Theorem 2 is best possible. This was known: [KL] quote a $`d`$-representable example from Montejano and Oliveros.

Section 6 gives a weaker bound for all tolerances $`t`$ that has the conjectured order of magnitude $`d^{t+1}`$ for fixed $`t`$. Section 7 contains two consequences.

The proof of Theorem 1 writes one module as a direct summand of a tensor power of a complex of regularity at most $`e`$. Section 2 collects the facts on regularity that are used. They are standard facts on squarefree modules, stated here for functors on the lattice of subsets.

## 2. Modules on the lattice of subsets

Let $`V`$ be a finite set with a fixed linear order. A *module* $`N`$ on $`V`$ consists of a finite-dimensional vector space $`N(F)`$ for every $`F\subseteq V`$ and linear maps $`N(F)\to N(F')`$ for $`F\subseteq F'`$, compatible with composition, with the identity for $`F=F'`$. Maps of modules commute with these maps. Kernels, cokernels, direct sums and exactness are taken at each $`F`$ separately. Complexes of modules are bounded, and differentials lower the degree by 1.

**Koszul complexes and regularity.** For $`u\notin F`$ let $`\mathrm{sgn}(u,F)=(-1)^{a}`$, where $`a`$ is the number of elements of $`F`$ smaller than $`u`$. For $`W\subseteq V`$ and a module $`N`$ let $`\mathcal K_W(N)`$ be the complex with

```math
\mathcal K_W(N)_i=\bigoplus_{F\subseteq W,\ |W\setminus F|=i}N(F),
```

whose differential maps $`N(F)`$ to $`N(F\cup u)`$, for $`u\in W\setminus F`$, by $`\mathrm{sgn}(u,F)`$ times the structure map. For a complex $`N`$ use the total complex. Let $`H_i(N;W)`$ be its homology in degree $`i`$, and put

```math
\mathop{\mathrm{reg}}N=\max\{|W|-i:\ H_i(N;W)\ne 0\},
```

with value $`-\infty`$ if all these groups vanish. If $`N`$ is a single module in degree 0, then $`|W|-i`$ is the size of the sets $`F`$ that occur in degree $`i`$ of $`\mathcal K_W(N)`$.

The functors $`\mathcal K_W`$ are exact. This gives (a), (b) and (c).

* (a) Quasi-isomorphic complexes have the same regularity. A direct summand of $`N`$ has regularity at most $`\mathop{\mathrm{reg}}N`$.
* (b) If a complex has a finite filtration by subcomplexes whose quotients have regularity at most $`m`$, then its regularity is at most $`m`$.
* (c) A module $`N`$ placed in degree $`j`$ has regularity $`\mathop{\mathrm{reg}}N-j`$. More generally, moving a complex down by $`a`$ degrees raises the regularity by $`a`$. By (b), a complex with terms $`N_j`$ in degree $`j`$ has regularity at most $`\max_j(\mathop{\mathrm{reg}}N_j-j)`$.

**Free modules.** For $`G\subseteq V`$ let $`S_G(F)=k`$ if $`F\supseteq G`$ and $`S_G(F)=0`$ otherwise, with identity maps between the copies of $`k`$. The complex $`\mathcal K_W(S_G)`$ is zero if $`G\not\subseteq W`$. It is $`k`$ in degree 0 if $`G=W`$. If $`G\subsetneq W`$, it is up to signs the augmented cochain complex of the full simplex on $`W\setminus G\neq\emptyset`$, so it is exact. Hence $`\mathop{\mathrm{reg}}S_G=|G|`$.

**Lemma 4.** A complex $`N`$ with $`\mathop{\mathrm{reg}}N\le m`$ is quasi-isomorphic to a bounded complex $`P`$ such that each $`P_i`$ is a finite direct sum of modules $`S_G`$ with $`|G|\le i+m`$.

*Proof.* Modules on $`V`$ are the finite-dimensional modules over the incidence algebra of the lattice of subsets of $`V`$. The $`S_G`$ are its indecomposable projective modules. So $`N`$ has a minimal projective resolution $`P\to N`$, that is, a quasi-isomorphism from a complex $`P`$ of projective modules, with $`P_i=0`$ for small $`i`$, whose differential maps $`P_i`$ into the radical of $`P_{i-1}`$. Let $`b_i(G)`$ be the multiplicity of $`S_G`$ in $`P_i`$. By the computation above, $`\mathcal K_W(P_i)`$ has homology only in degree 0, and there it is the cokernel of $`\bigoplus_{u\in W}P_i(W\setminus u)\to P_i(W)`$, which is the value at $`W`$ of $`P_i`$ modulo its radical. It has dimension $`b_i(W)`$. Therefore $`H_i(P;W)`$ is the homology in degree $`i`$ of the complex with terms $`(P_i/\mathrm{rad}\,P_i)(W)`$, whose differential is zero by minimality. So $`b_i(W)=\dim H_i(N;W)`$. This is zero for all but finitely many $`i`$, and it is zero if $`|W|-i>m`$. $`\square`$

**Products.** For complexes $`N,M`$ let $`(N\boxtimes M)(F)=N(F)\otimes_k M(F)`$, with the usual total degree and differential.

**Lemma 5.** $`\mathop{\mathrm{reg}}(N\boxtimes M)\le \mathop{\mathrm{reg}}N+\mathop{\mathrm{reg}}M`$.

*Proof.* If one side has regularity $`-\infty`$, it is exact by Lemma 4 and the product is exact. Otherwise let $`m,m'`$ be the two regularities. The product over a field preserves quasi-isomorphisms, so $`N`$ and $`M`$ may be replaced by complexes $`P,Q`$ as in Lemma 4. Clearly $`S_G\boxtimes S_H=S_{G\cup H}`$. So the term of $`P\boxtimes Q`$ in degree $`n`$ is a sum of modules $`S_{G\cup H}`$ with $`|G|\le i+m`$, $`|H|\le j+m'`$ and $`i+j=n`$. These have regularity $`|G\cup H|\le n+m+m'`$. Now use (c). $`\square`$

**Convex families.** A family $`\mathcal A`$ of subsets of $`V`$ is *convex* if $`F\subseteq F'\subseteq F''`$ and $`F,F''\in\mathcal A`$ imply $`F'\in\mathcal A`$. Then there is a module $`k_{\mathcal A}`$ with $`k_{\mathcal A}(F)=k`$ for $`F\in\mathcal A`$ and $`k_{\mathcal A}(F)=0`$ otherwise, in which $`k_{\mathcal A}(F)\to k_{\mathcal A}(F')`$ is the identity whenever $`F,F'\in\mathcal A`$. An intersection of convex families is convex, and $`k_{\mathcal A}\boxtimes k_{\mathcal B}=k_{\mathcal A\cap\mathcal B}`$.

* (d) If $`X`$ is a simplicial complex on $`V`$, then $`\mathcal K_W(k_X)`$ is the augmented cochain complex of $`X[W]`$, with the faces of size $`s`$ in degree $`|W|-s`$. So $`H_i(k_X;W)=\tilde H^{|W|-i-1}(X[W];k)`$. If $`X`$ is not void, this gives $`\mathop{\mathrm{reg}}k_X=L(X)`$, because $`\tilde H^{-1}(X[\emptyset])\ne 0`$ makes the left side nonnegative.
* (e) Let $`G`$ and $`U`$ be disjoint subsets of $`V`$, let $`\mathcal A`$ be a convex family of subsets of $`U`$ and let $`\mathcal A'=\{G\cup F:F\in\mathcal A\}`$, as a family of subsets of $`V`$. Then $`\mathop{\mathrm{reg}}k_{\mathcal A'}=|G|+\mathop{\mathrm{reg}}k_{\mathcal A}`$. Indeed $`\mathcal K_W(k_{\mathcal A'})=0`$ unless $`G\subseteq W`$. If $`G\subseteq W`$, it agrees with $`\mathcal K_{W\cap U}(k_{\mathcal A})`$ up to signs and a shift of the degree, where the place of $`F`$ becomes the place of $`G\cup F`$. By the remark after the definition, regularity is the largest size of the sets at a place with nonzero homology, and all sizes increase by $`|G|`$.

## 3. The main lemma

Let $`K`$ be a $`d`$-Leray complex on $`V`$. Let $`Y\subseteq V`$ be a nonempty set, $`r=|Y|`$ and $`U=V\setminus Y`$. Put

```math
\mathcal E_Y=\{F\subseteq U:\ F\cup Y\notin K,\ \text{and } F\cup(Y\setminus y)\in K\text{ for every }y\in Y\}.
```

This family is convex, since the first condition passes to larger sets and the second to smaller sets. In this section modules live on the ground set $`U`$.

**Proposition 6.** If $`\mathcal E_Y\ne\emptyset`$, then $`r\le d+1`$ and $`\mathop{\mathrm{reg}}k_{\mathcal E_Y}\le r(d+1-r)`$.

*Proof.* **Step 1, a complex of regularity at most $`d`$.** For $`G\subseteq Y`$ let $`M_G=k_{\mathcal A}`$ for the family $`\mathcal A=\{F\subseteq U:F\cup G\in K\}`$, which is closed under taking subsets. Write $`e_G`$ for the basis vector of $`M_G(F)`$ if $`F\cup G\in K`$, and let $`e_G=0`$ in $`M_G(F)`$ otherwise. Let $`D`$ be the complex of modules with

```math
D_{-j}=\bigoplus_{G\subseteq Y,\ |G|=j}M_G\quad(0\le j\le r),\qquad \partial e_G=\sum_{y\in Y\setminus G}\mathrm{sgn}(y,G)\,e_{G\cup y}.
```

The maps $`M_G\to M_{G\cup y}`$ are maps of modules because both families are closed under taking subsets and the second is contained in the first.

Let $`W\subseteq U`$. The total complex $`\mathcal K_W(D)`$ has one basis vector for every pair $`(F,G)`$ with $`F\subseteq W`$, $`G\subseteq Y`$, $`F\cup G\in K`$, in degree $`|W\setminus F|-|G|=|W|-|F\cup G|`$. Its differential adds one element of $`W`$ or of $`Y`$ to $`F\cup G`$. Order $`V`$ so that $`U`$ comes before $`Y`$. Then $`\mathrm{sgn}(y,F\cup G)=(-1)^{|F|}\mathrm{sgn}(y,G)`$ and $`\mathrm{sgn}(u,F\cup G)=\mathrm{sgn}(u,F)`$. In the total complex the differential of $`D`$ carries the sign $`(-1)^{|W\setminus F|}=(-1)^{|W|}(-1)^{|F|}`$. After multiplying the basis vector of $`(F,G)`$ by $`(-1)^{|W||G|}`$ this becomes the augmented cochain complex of $`K[W\cup Y]`$. Hence

```math
H_i(D;W)=\tilde H^{\,s-1}(K[W\cup Y];k),\qquad s=|W|-i .
```

Since $`K`$ is $`d`$-Leray, this vanishes for $`s-1\ge d`$. So $`\mathop{\mathrm{reg}}D\le d`$.

**Step 2, removing the last term.** The map $`\partial:D_{-(r-1)}\to D_{-r}=M_Y`$ is surjective: if $`F\cup Y\in K`$, then $`F\cup(Y\setminus y)\in K`$ and $`e_{Y\setminus y}`$ maps to $`\pm e_Y`$. Let $`D'`$ be the subcomplex of $`D`$ with $`D'_{-j}=D_{-j}`$ for $`j\le r-2`$, with $`D'_{-(r-1)}=\ker(D_{-(r-1)}\to M_Y)`$ and with $`D'_{-r}=0`$. The quotient $`D/D'`$ is the exact complex $`D_{-(r-1)}/\ker\to M_Y`$. So $`D'`$ is quasi-isomorphic to $`D`$ and $`\mathop{\mathrm{reg}}D'\le d`$. The lowest degree of $`D'`$ is $`-(r-1)`$.

**Step 3, a map from $`D'`$.** For $`y\in Y`$ let $`\varepsilon_y=\mathrm{sgn}(y,Y\setminus y)`$, so that $`\partial e_{Y\setminus y}=\varepsilon_y e_Y`$. For $`F\in\mathcal E_Y`$ we have $`M_Y(F)=0`$, and $`D'_{-(r-1)}(F)`$ has the basis $`e_{Y\setminus y}`$, $`y\in Y`$. Define

```math
\varphi_F:D'_{-(r-1)}(F)\to k_{\mathcal E_Y}(F)=k,\qquad \varphi_F(e_{Y\setminus y})=\varepsilon_y,
```

and $`\varphi_F=0`$ for $`F\notin\mathcal E_Y`$. This is a map of modules $`\varphi:D'_{-(r-1)}\to k_{\mathcal E_Y}`$. To see this let $`F\subseteq F'\subseteq U`$. If $`F'\notin\mathcal E_Y`$, the target at $`F'`$ is zero. If $`F,F'\in\mathcal E_Y`$, the structure map sends $`e_{Y\setminus y}`$ to $`e_{Y\setminus y}`$. Let $`F'\in\mathcal E_Y`$ and $`F\notin\mathcal E_Y`$. Then $`F\cup(Y\setminus y)\subseteq F'\cup(Y\setminus y)\in K`$ for every $`y`$, so $`F\notin\mathcal E_Y`$ forces $`F\cup Y\in K`$. An element $`\sum_y c_ye_{Y\setminus y}`$ of $`D'_{-(r-1)}(F)`$ is in the kernel of $`\partial`$, so $`\sum_y c_y\varepsilon_y=0`$, and its image at $`F'`$ is mapped to $`\sum_yc_y\varepsilon_y=0`$ by $`\varphi_{F'}`$. This is what is needed.

If $`r\ge 2`$, the composite $`D'_{-(r-2)}\to D'_{-(r-1)}\to k_{\mathcal E_Y}`$ is zero. At $`F\in\mathcal E_Y`$ this says that, for $`|G|=r-2`$, the number $`\sum_{y\in Y\setminus G}\mathrm{sgn}(y,G)\,\varepsilon_{y'}`$ is zero, where $`y'`$ is the element of $`Y`$ outside $`G\cup y`$. This is the coefficient of $`e_Y`$ in $`\partial\partial e_G`$ in the cochain complex of the full simplex on $`Y`$, so it vanishes.

So $`\varphi`$ defines a chain map $`p:D'\to k_{\mathcal E_Y}\{r-1\}`$, where $`N\{a\}`$ denotes the module $`N`$ placed in degree $`-a`$.

**Step 4, maps into $`D'`$.** For $`v\in Y`$ let

```math
\mathcal I_v=\{F\subseteq U:\ F\cup(Y\setminus v)\in K,\ F\cup Y\notin K\}.
```

This family is convex, and $`\mathcal E_Y=\bigcap_{v\in Y}\mathcal I_v`$. For $`F\in\mathcal I_v`$ we have $`M_Y(F)=0`$, so $`e_{Y\setminus v}\in D'_{-(r-1)}(F)`$. Let $`\iota_v:k_{\mathcal I_v}\to D'_{-(r-1)}`$ send $`1`$ to $`\varepsilon_ve_{Y\setminus v}`$ at each $`F\in\mathcal I_v`$. This is a map of modules: let $`F\subseteq F'`$ and $`F\in\mathcal I_v`$. If $`F'\in\mathcal I_v`$ the claim is clear. If $`F'\notin\mathcal I_v`$, then $`F'\cup Y\supseteq F\cup Y`$ is not in $`K`$, so $`F'\cup(Y\setminus v)\notin K`$ and $`e_{Y\setminus v}=0`$ at $`F'`$. Since $`-(r-1)`$ is the lowest degree of $`D'`$, the map $`\iota_v`$ is a chain map $`k_{\mathcal I_v}\{r-1\}\to D'`$.

At $`F\in\mathcal E_Y`$ we have $`F\in\mathcal I_v`$, and $`p\,\iota_v`$ sends $`1`$ to $`\varepsilon_v^2=1`$.

**Step 5, a direct summand.** Take the product over all $`v\in Y`$:

```math
\boxtimes_{v\in Y}k_{\mathcal I_v}\{r-1\}\ \xrightarrow{\ \boxtimes\iota_v\ }\ D'^{\,\boxtimes r}\ \xrightarrow{\ p^{\boxtimes r}\ }\ (k_{\mathcal E_Y}\{r-1\})^{\boxtimes r}.
```

The first complex is $`k_{\mathcal I}`$ with $`\mathcal I=\bigcap_v\mathcal I_v=\mathcal E_Y`$, placed in degree $`-r(r-1)`$. The last one is $`k_{\mathcal E_Y}`$ in the same degree. By Step 4 the composite is, up to one global sign, the identity at every $`F\in\mathcal E_Y`$. So $`k_{\mathcal E_Y}\{r(r-1)\}`$ is a direct summand of $`D'^{\,\boxtimes r}`$. By (a), (c) and Lemma 5,

```math
\mathop{\mathrm{reg}}k_{\mathcal E_Y}+r(r-1)\ \le\ \mathop{\mathrm{reg}}D'^{\,\boxtimes r}\ \le\ rd ,
```

which is $`\mathop{\mathrm{reg}}k_{\mathcal E_Y}\le r(d+1-r)`$.

Finally let $`F`$ be a minimal member of $`\mathcal E_Y`$. Then $`\mathcal K_F(k_{\mathcal E_Y})`$ is $`k`$ in degree 0, so $`\mathop{\mathrm{reg}}k_{\mathcal E_Y}\ge|F|\ge0`$. Hence $`r\le d+1`$. $`\square`$

**Proof of Theorem 1.** Apply Proposition 6 to $`K=\Lambda`$, $`d=e`$, $`Y=T`$. Since $`T\notin\Lambda`$, no $`F\cup T`$ is in $`\Lambda`$, so $`\mathcal E_T=R`$. If $`R`$ is not void, then $`L(R)=\mathop{\mathrm{reg}}k_R`$ by (d). $`\square`$

## 4. Proof of Theorem 2

If $`K`$ is void, so is $`T_1(K)`$. Let $`K`$ be a nonvoid $`d`$-Leray complex on $`V`$. In this section modules live on $`V`$. For $`F\notin K`$ let

```math
Z(F)=\{y\in F:\ F\setminus y\in K\}.
```

Then $`\mathcal A=T_1(K)\setminus K`$ is the family of all $`F\notin K`$ with $`Z(F)\ne\emptyset`$.

*If $`F\subseteq F'`$ and $`F\notin K`$, then $`Z(F')\subseteq Z(F)`$.* Let $`y\in Z(F')`$. If $`y\notin F`$, then $`F\subseteq F'\setminus y\in K`$, a contradiction. So $`y\in F`$ and $`F\setminus y\subseteq F'\setminus y\in K`$.

For a nonempty set $`Y\subseteq V`$ let $`\mathcal B_Y=\{F\notin K:\ Y\subseteq Z(F)\}`$. By the statement just proved, $`\mathcal A`$ and all $`\mathcal B_Y`$ are convex. Moreover $`\mathcal B_Y=\{Y\cup F:\ F\in\mathcal E_Y\}`$. So by (e) and Proposition 6, every nonempty $`\mathcal B_Y`$ with $`|Y|=r`$ satisfies $`r\le d+1`$ and

```math
\mathop{\mathrm{reg}}k_{\mathcal B_Y}\ \le\ r+r(d+1-r)=r(d+2-r).
```

**An exact sequence.** Put $`N_j=\bigoplus_{|Y|=j}k_{\mathcal B_Y}`$. There is an exact sequence of modules

```math
0\to k_{\mathcal A}\to N_1\to N_2\to\cdots\to N_{|V|}\to 0,
```

whose maps have the components $`\pm1:k_{\mathcal B_Y}(F)\to k_{\mathcal B_{Y\cup y}}(F)`$ for $`F\in\mathcal B_{Y\cup y}`$, with the usual signs $`\mathrm{sgn}(y,Y)`$, and start with $`k_{\mathcal A}(F)\to k_{\mathcal B_{\{y\}}}(F)`$, $`1\mapsto1`$, for $`F\in\mathcal B_{\{y\}}`$. These are maps of modules: if $`F\subseteq F'`$, $`F\notin K`$ and $`F'\in\mathcal B_{Y\cup y}`$, then $`Y\cup y\subseteq Z(F')\subseteq Z(F)`$, so also $`F\in\mathcal B_{Y\cup y}`$, and both ways around the square send $`1`$ to the same sign. If $`F'\notin\mathcal B_{Y\cup y}`$, both ways give zero. At a fixed $`F`$ the sequence is zero if $`F\notin\mathcal A`$. If $`F\in\mathcal A`$, it is the augmented cochain complex of the full simplex on the nonempty set $`Z(F)`$, which is exact.

So $`k_{\mathcal A}`$ is quasi-isomorphic to the complex with $`N_j`$ in degree $`-(j-1)`$. By (c),

```math
\mathop{\mathrm{reg}}k_{\mathcal A}\ \le\ \max_{1\le r\le d+1}(r(d+2-r)+r-1)=\max_{1\le r\le d+1}r(d+3-r)-1\ \le\ \left\lfloor\frac{(d+3)^2}{4}\right\rfloor-1 .
```

Here only those $`r`$ matter for which some $`\mathcal B_Y`$ with $`|Y|=r`$ is not empty.

**End of the proof.** The families $`K\subseteq T_1(K)`$ are closed under taking subsets, so $`0\to k_{\mathcal A}\to k_{T_1(K)}\to k_K\to0`$ is an exact sequence of modules. By (b) and (d), $`L(T_1(K))\le\max(\mathop{\mathrm{reg}}k_{\mathcal A},d)`$. Finally $`r=1`$ gives $`d\le d+1=1\cdot(d+3-1)-1\le\lfloor(d+3)^2/4\rfloor-1`$. $`\square`$

## 5. Proof of Theorem 3

Let $`1\le r\le d+1`$ and $`p=d+2-r\ge1`$. Let $`V`$ be the disjoint union of a set $`Y`$ of $`r`$ points and sets $`P_y`$ of $`p`$ points, one for each $`y\in Y`$. Then $`|V|=r(p+1)=r(d+3-r)`$. Let $`\Gamma`$ be the graph on $`V`$ in which $`Y`$ is a clique and each $`y`$ is joined to all points of $`P_y`$. There are no other edges. Let

```math
K=\{\sigma\subseteq V:\ V\setminus\sigma\text{ contains an edge of }\Gamma\}.
```

*$`K`$ is $`d`$-Leray.* Let $`U=\bigcup_yP_y`$. A set $`\sigma`$ with $`|\sigma\cap Y|\le r-2`$ is in $`K`$. A set with $`\sigma\supseteq Y`$ is not in $`K`$. A set with $`\sigma\cap Y=Y\setminus y`$ is in $`K`$ if and only if $`P_y\not\subseteq\sigma`$. Let $`K'=\{\sigma\in K:|\sigma\cap Y|\le r-2\}`$. This is a subcomplex, and $`0\to k_{K\setminus K'}\to k_K\to k_{K'}\to0`$ is exact.

If $`r=1`$, then $`K'`$ is void. If $`r\ge2`$, then $`K'`$ is the join of the complex $`X`$ of all sets of at most $`r-2`$ points of $`Y`$ with the full simplex on $`U`$. An induced subcomplex of $`K'`$ that uses a point of $`U`$ is a cone, and one that does not has dimension at most $`r-3`$. So $`\mathop{\mathrm{reg}}k_{K'}\le r-2\le d`$.

Members of $`K\setminus K'`$ that belong to different $`y`$ are not comparable, so $`k_{K\setminus K'}`$ is the direct sum of the modules $`k_{\mathcal C_y}`$ with $`\mathcal C_y=\{(Y\setminus y)\cup F:\ F\subseteq U,\ P_y\not\subseteq F\}`$. By (e) and (d), $`\mathop{\mathrm{reg}}k_{\mathcal C_y}=r-1+L(Q)`$, where $`Q`$ is the join of the boundary of the simplex on $`P_y`$ with the full simplex on $`U\setminus P_y`$. Its Leray number is $`p-1`$. So $`\mathop{\mathrm{reg}}k_{\mathcal C_y}=r+p-2=d`$, and $`L(K)\le d`$ by (b).

*$`T_1(K)`$ is the boundary of the simplex on $`V`$.* The complement of $`V\setminus x`$ is one point, so $`V\setminus x\notin K`$ for all $`x`$, and $`V\notin T_1(K)`$. Every $`x\in V`$ has a neighbour $`x'`$ in $`\Gamma`$ because $`p\ge1`$. So $`V\setminus\{x,x'\}\in K`$ and $`V\setminus x\in T_1(K)`$. Hence $`L(T_1(K))=|V|-1=r(d+3-r)-1`$.

*The complex $`R`$ for $`T=Y`$.* We have $`Y\notin K`$, and $`R=\{F\subseteq U:\ P_y\not\subseteq F\text{ for every }y\in Y\}`$ is the join of the boundaries of the $`r`$ simplices on the sets $`P_y`$. It is a sphere of dimension $`r(p-1)-1`$ (the complex $`\{\emptyset\}`$ if $`p=1`$). So $`L(R)\ge r(p-1)=r(d+1-r)`$, and equality holds by Theorem 1. $`\square`$

## 6. All tolerances

Kim and Lew prove a bound of order $`d^{t+1}`$ for $`L(T_t(K))`$, for fixed $`t`$, if $`K`$ is $`d`$-collapsible (Theorem 1.5 of [KL]). For fixed $`t`$ this is the order of the conjectured bound $`\eta(d+1,t+1)-1`$. The following proposition gives the same order for all $`d`$-Leray complexes. For $`t\ge2`$ it is larger than the conjectured bound, and Conjecture 1.3 of [KL] stays open there.

**Proposition 7.** Let $`K`$ be a nonvoid $`d`$-Leray complex and $`t\ge1`$. Then

```math
L(T_t(K))\ \le\ L(T_{t-1}(K))+(d+1)^t(d+t+1).
```

Hence $`L(T_t(K))\le d+\sum_{j=1}^t(d+1)^j(d+j+1)`$.

*Proof.* For $`F\subseteq V`$ let $`\tau(F)`$ be the smallest size of a set $`C\subseteq F`$ with $`F\setminus C\in K`$. Then $`\tau(F)\le\tau(F')`$ for $`F\subseteq F'`$, and $`T_t(K)=\{F:\tau(F)\le t\}`$. So $`\mathcal A=T_t(K)\setminus T_{t-1}(K)=\{F:\tau(F)=t\}`$ is convex. For $`F\in\mathcal A`$ let $`\mathcal C(F)`$ be the set of all $`M\subseteq F`$ with $`|M|=t`$ and $`F\setminus M\in K`$. It is not empty.

*If $`F\subseteq F'`$ are in $`\mathcal A`$, then $`\mathcal C(F')\subseteq\mathcal C(F)`$.* Let $`M\in\mathcal C(F')`$. Then $`F\setminus(M\cap F)\subseteq F'\setminus M\in K`$, so $`|M\cap F|\ge\tau(F)=t`$. Hence $`M\subseteq F`$ and $`M\in\mathcal C(F)`$.

*We have $`|\mathcal C(F)|\le(d+1)^t`$.* The boundary of a simplex with $`s+1`$ points has homology in dimension $`s-1`$. So a minimal set that is not in $`K`$ has at most $`d+1`$ points. We show by induction on $`j`$ that a set $`F`$ has at most $`(d+1)^j`$ subsets $`M`$ with $`|M|=j`$ and $`F\setminus M\in K`$, if $`\tau(F)\ge j`$. For $`j=0`$ this is clear. For $`j\ge1`$ the set $`F`$ contains a minimal nonface $`e`$. Every such $`M`$ contains some $`y\in e`$, and $`M\setminus y`$ is a set of the same kind for $`F\setminus y`$ and $`j-1`$, where $`\tau(F\setminus y)\ge j-1`$.

For a nonempty family $`\mathcal M`$ of $`t`$-element subsets of $`V`$ let $`\mathcal B_{\mathcal M}=\{F\in\mathcal A:\mathcal M\subseteq\mathcal C(F)\}`$. This family is convex. As in Section 4 there is an exact sequence $`0\to k_{\mathcal A}\to N_1\to N_2\to\cdots`$ with $`N_j=\bigoplus_{|\mathcal M|=j}k_{\mathcal B_{\mathcal M}}`$. At $`F\in\mathcal A`$ it is the augmented cochain complex of the full simplex on $`\mathcal C(F)`$. By (c),

```math
\mathop{\mathrm{reg}}k_{\mathcal A}\le\max_{\mathcal M}(\mathop{\mathrm{reg}}k_{\mathcal B_{\mathcal M}}+|\mathcal M|-1),
```

where $`\mathcal M`$ runs through the families with $`\mathcal B_{\mathcal M}\ne\emptyset`$. These have $`|\mathcal M|\le(d+1)^t`$.

For $`M\in\mathcal M`$ let $`\mathcal P_M=\{F\subseteq V:M\subseteq F,\ F\setminus M\in K\}`$. By (e) and (d), $`\mathop{\mathrm{reg}}k_{\mathcal P_M}\le t+d`$. Let $`\mathcal P=\bigcap_{M\in\mathcal M}\mathcal P_M`$. By Lemma 5, $`\mathop{\mathrm{reg}}k_{\mathcal P}\le|\mathcal M|(t+d)`$ and

```math
\mathop{\mathrm{reg}}k_{\mathcal P\cap T_{t-1}(K)}\le|\mathcal M|(t+d)+L(T_{t-1}(K)).
```

All members of $`\mathcal P`$ are in $`T_t(K)`$, and $`\mathcal B_{\mathcal M}=\mathcal P\setminus T_{t-1}(K)`$. So there is an exact sequence $`0\to k_{\mathcal B_{\mathcal M}}\to k_{\mathcal P}\to k_{\mathcal P\cap T_{t-1}(K)}\to0`$. By (b) and (c), $`k_{\mathcal B_{\mathcal M}}`$ is quasi-isomorphic to the complex with $`k_{\mathcal P}`$ in degree 0 and $`k_{\mathcal P\cap T_{t-1}(K)}`$ in degree $`-1`$, and therefore

```math
\mathop{\mathrm{reg}}k_{\mathcal B_{\mathcal M}}\le|\mathcal M|(t+d)+L(T_{t-1}(K))+1 .
```

Together we get $`\mathop{\mathrm{reg}}k_{\mathcal A}\le|\mathcal M|(t+d+1)+L(T_{t-1}(K))`$ for some $`\mathcal M`$ with $`|\mathcal M|\le(d+1)^t`$. The exact sequence $`0\to k_{\mathcal A}\to k_{T_t(K)}\to k_{T_{t-1}(K)}\to0`$ and (b) finish the proof. $`\square`$

## 7. Consequences

**Squarefree symbolic squares.** Let $`I`$ be a proper squarefree monomial ideal in a polynomial ring $`S`$ over $`k`$, and let $`I^{\{2\}}`$ be the ideal generated by the squarefree monomials in the second symbolic power of $`I`$. By the translation in Section 3 of [S], Theorem 2 says that $`\mathop{\mathrm{reg}}(S/I^{\{2\}})\le\lfloor(\mathop{\mathrm{reg}}(S/I)+3)^2/4\rfloor-1`$.

**A colourful Helly theorem with tolerance one.** Let $`m=\lfloor(d+3)^2/4\rfloor`$, and let $`\mathcal F_1,\dots,\mathcal F_m`$ be finite families of nonempty convex sets in $`\mathbb R^d`$. Suppose that among any $`m`$ sets $`A_1\in\mathcal F_1,\dots,A_m\in\mathcal F_m`$ there are $`m-1`$ with a common point. Then there is an $`i`$ and a point that lies in all members of $`\mathcal F_i`$ except at most one.

*Proof.* Let $`V`$ be the disjoint union of the $`\mathcal F_i`$ and let $`K`$ be the nerve of this family. It is $`d`$-Leray, so $`X=T_1(K)`$ is $`(m-1)`$-Leray by Theorem 2. Let $`M`$ be the matroid on $`V`$ whose independent sets contain at most one member of each $`\mathcal F_i`$, with rank function $`\rho`$. By assumption every independent set is in $`X`$. By a theorem of Kalai and Meshulam ([KM], Theorem 1.6), there is $`\sigma\in X`$ with $`\rho(V\setminus\sigma)\le m-1`$. So $`V\setminus\sigma`$ misses some $`\mathcal F_i`$, that is, $`\mathcal F_i\subseteq\sigma\in T_1(K)`$. $`\square`$

If some $`\mathcal F_i`$ is empty the statement is trivial, and an independent set that is not a basis is contained in a basis if all $`\mathcal F_i`$ are nonempty. The same proof works for every family whose nerve is $`d`$-Leray, for example for good covers in $`\mathbb R^d`$. For $`d=2`$ and $`m=6`$ this is Corollary 6.6 of [KL].

## References

* [KL] M. Kim and A. Lew, *Leray numbers of tolerance complexes*, https://arxiv.org/abs/2109.03030 . Conjectures 1.3, 1.4 and 5.2, Theorem 1.5, Corollary 6.6.
* [KM] G. Kalai and R. Meshulam, *A topological colorful Helly theorem*, Advances in Mathematics 191 (2005), 305–311, https://doi.org/10.1016/j.aim.2004.03.009 .
* [S] S. Selvaraja, *Tolerance complexes of chordal graphs and squarefree symbolic powers*, https://arxiv.org/abs/2611.14384 . Lemma 6.1, Question 6.2, Theorem 6.3.
