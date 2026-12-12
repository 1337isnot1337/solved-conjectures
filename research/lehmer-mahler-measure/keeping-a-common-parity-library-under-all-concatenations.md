# Keeping a common parity library under all concatenations

Let $`\beta`$ be an algebraic unit of degree $`d`$, let $`O=\mathbb Z[\beta]`$, and let $`u`$ count its conjugates on the unit circle, counting a complex pair twice. Suppose $`B`$ is a finite set of endpoints of $`r`$ stacked binary words at $`y=\beta^2`$. For a finite nonempty set $`T`$ of positive odd shifts, suppose every map $`(b,b')\mapsto b+\beta^t b'`$, $`t\in T`$, is injective on $`B\times B`$. Choose one physical width $`n`$ for these two-input words, using zeros for padding. At each prescribed shift the digits of the stacked endpoint lie in $`\{0,\ldots,r\}`$, so differences have coefficients of absolute value at most $`r`$. [A common binary library for odd dilations of one return](a-common-binary-library-for-odd-dilations-of-one-return.md)

For a conjugate modulus $`a`$ put $`C(a)=r/(1-a)`$ if $`a\lt1`$, $`C(1)=rn`$, and $`C(a)=r\min(n,1/(a-1))`$ if $`a\gt1`$. Set

```math
 C=\prod_\sigma C(|\sigma\beta|),\qquad L=1+\lfloor C^{1/d}\rfloor,\qquad
 L^d\le 2^d\max(1,C)\le C_{\beta,r}\,n^u.                             \tag{1}
```

There is one $`B'\subset B`$ of size at least $`|B|/L^d`$, independent of all future schedules, for which the following map is injective for every $`q\ge1`$ and every prescribed list $`t_0,\ldots,t_{q-1}\in T`$:

```math
 (B'\times B')^q\longrightarrow O,\qquad
 (b_i,b_i')_{i\lt q}\longmapsto
       \sum_{i=0}^{q-1}\beta^{ni}(b_i+\beta^{t_i}b_i').                \tag{2}
```

The same $`B'`$ passes all tests, each with its prescribed schedule. For $`r=1`$ the map uses disjoint sites in one $`qn`$-site binary word. At $`r\gt1`$ it uses $`r`$ copies on the same sites and gives at least $`|B'|^{2q/r}`$ outputs for a single word.

Choose the largest class of $`B`$ modulo $`LO`$. The index is $`L^d`$ since $`O`$ is a free integer module of rank $`d`$. If distinct tuples collided in (2), discard all blocks before their first differing block and divide by the corresponding unit power of $`\beta`$. The difference $`\Delta`$ at this block is nonzero by the two-input injection. It lies in $`LO`$ because each library difference lies there and $`\beta^{t_i}\in O`$. The carry $`c=\beta^{-n}\Delta`$ also belongs to $`LO`$. At an embedding with modulus $`a\ge1`$ the reversed current block gives $`|\sigma c|\le r\sum_{j=1}^n a^{-j}\le C(a)`$. At $`a\lt1`$ the supposed collision makes $`c`$ equal the negative of the future tail of digit differences, so $`|\sigma c|\le r/(1-a)`$ for any tail length. It follows that $`|\mathrm{Norm}(c)|\le C`$. But any nonzero $`c\in LO`$ has $`|\mathrm{Norm}(c)|\ge L^d\gt C`$. Choosing a congruence class on the input alphabet preserves all its Cartesian choices. [Carry bounds between physical blocks](independent-alphabets-in-consecutive-binary-blocks.md#which-differences-can-an-earlier-block-cancel)

## The rate at a fixed source

Let $`\nu_w`$ be the signed $`r`$-stack lane law and $`S=\mathbb Z[y]\cap\beta\mathbb Z[y]`$. Both $`N_w=\sum_{z\in S}\nu_w(z)^2`$ and $`J_w=\sum_{z\in S}\nu_w(z)\nu_w(\beta^{-1}z)`$ are positive and supermultiplicative in $`w`$. The first event asks that two independent signed endpoints coincide in $`S`$. Requiring this in both contiguous subwords implies the combined event, since $`yS=S`$. The second event asks that one endpoint equal $`\beta`$ times the other. Requiring this separately on the two subwords suffices because multiplication commutes with the shift $`y^w`$. Fekete's lemma applies to $`-\ln N_w`$ and $`-\ln J_w`$. Because $`a_1(w)=J_w/N_w`$, the limit $`\lambda(\beta,r)=\lim_{v\to\infty}[-\ln a_1(v)]/v`$ exists at each fixed degree-preserving square and stack parameter. The exponent is finite by the probability of the all-zero signed paths. For a fixed nontorsion source, finitely many effective strides contain a witness with positive loss per lane site at all sufficiently large dyadic terminal widths. One of these strides supplies such a witness along a subsequence of its lane widths tending to infinity, so its $`\lambda`$ is positive. [The fixed-source separation](what-a-small-conditional-parity-affinity-forces-in-the-support.md#a-fixed-nontorsion-source), [the effective stride carrying the conditional collision rate](the-effective-stride-carrying-the-conditional-collision-rate.md)

Fix such a stride. Choose $`K=K(v)\to\infty`$ with $`K/v\to\kappa`$ and $`0\le\kappa\lt\min(1,\lambda/(2b(r)))`$. At $`w=v-K`$ the conditional-support estimate gives $`\varepsilon\le(K+1)\exp(2Kb(r))a_1(v)`$. The common-library bound gives $`|B|\ge1/(4\varepsilon)`$ for the $`K`$ odd shifts through $`2K-1`$, each fitting $`n=2v`$. At this fixed source (1) costs only $`O_{\beta,r}(\ln v)`$ in log cardinality, once, before any schedule or number of blocks is chosen. Consequently the same $`B'`$ for every $`q`$ and schedule satisfies

```math
 \liminf_{v\to\infty}\frac{\ln |B'|}{v}\ge \lambda-2\kappa b(r).       \tag{3}
```

For $`r=1`$ the $`2q`$ independent inputs give at least $`\exp[(\lambda-2\kappa b(r)-o(1))qn]`$ outputs at width $`qn`$. For $`r\gt1`$ the stack has this interpretation and the single-word rate is divided by $`r`$. The error $`o(1)`$ is taken in $`v`$ at the fixed source and is independent of $`q`$. A faithful prime reduction transfers the injectivity for that total tested width, for example when $`(2rqn)^d\exp[(qn-1)H(\beta)]\lt p`$. At a fixed prime the transfer condition limits the total width.

Repeated use preserves all internal Cartesian choices and consumes a fresh full block per use. The normalized exponent in (3) remains the conditional affinity rate up to the stated shift cost. Its lower bound here depends on the source.
