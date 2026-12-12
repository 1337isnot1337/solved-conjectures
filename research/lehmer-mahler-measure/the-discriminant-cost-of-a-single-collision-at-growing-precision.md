# The discriminant cost of a single collision at growing precision

Let $`p`$ be prime, $`2\le r\le p`$, and let $`x\in\mathbb F_p^\times`$ have multiplicative order $`q`$. A signed word $`W`$ has coefficients in $`\{-1,0,1\}`$. It witnesses precision $`r`$ if, at every integer $`y\equiv x\bmod p`$, its value is the same nonzero multiple of $`p^{r-1}`$ modulo $`p^r`$. Let $`J_r(p,x)`$ be the least width of such a word, counting positions from exponent zero. At precision two this is a single collision of ordinary subsets which fails at every lift of $`x`$.

Put $`Q=\ln p`$ and $`F(t)=(\ln(4+t)/\ln\ln(4+t))^3`$. For each fixed $`B>0`$, at every sufficiently large prime, simultaneously for $`q>\sqrt p`$ and $`2\le r\le Q^B`$,
```math
 J_r(p,x)\gg_B \frac{(r-1)^2 Q}{\ln^2(2Q)\,F(Q)}.                       \tag{1}
```
Under Lehmer's conjecture one may omit $`F(Q)`$. If one requires the marked factors of the signed word to occur only once, the lower bound is $`\gg_B (r-1)^2Q/\ln(2Q)`$ unconditionally. Thus when $`r/[\ln^2(2Q)F(Q)]\to\infty`$, even one witness needs more than any fixed multiple of $`rQ`$. The known construction uses $`O_B(r^2Q F(Q)\ln(2+r^2F(Q)))`$ positions in this range. Both estimates concern the same constant digit prescribed on every lift. [Construction at growing precision, (5)–(6)](one-signed-collision-failing-at-every-lift.md#prescribing-the-leading-difference-on-a-residue-class)

## What a single residue costs in a discriminant

Fix a word of width $`m`$ with $`k`$ nonzero coefficients. Remove its initial monomial and normalize the leading sign, preserving the witness condition since $`x\ne0`$. Write the resulting monic polynomial as $`\prod_i D_i`$, where $`D_i`$ is the product of the distinct monic irreducible factors occurring with multiplicity at least $`i`$. Each $`D_i`$ is squarefree. Let $`M_x`$ be the largest multiplicity of any irreducible factor vanishing at $`x`$ modulo $`p`$. For every such witness,
```math
 (r-1)^2\ln p
 \le M_x\sum_i \ln|\mathrm{disc}(D_i)|
 \le C M_x m\ln(2m).                                                     \tag{2}
```
Here and below a constant or linear factor by itself has discriminant one.

Choose an integer $`a`$ above $`x`$. Truncating the Hasse expansion of $`W(a+pZ)`$ modulo $`p^r`$ gives degree below $`r`$. Evaluation at $`Z=0,\ldots,r-1`$ has Vandermonde determinant prime to $`p`$. Thus the constant coefficient has valuation $`r-1`$ and all other coefficients are zero modulo $`p^r`$. In particular $`W(a+pz)`$ has valuation $`r-1`$ even for $`z`$ integral in any algebraic extension of $`\mathbb Q_p`$. Normalize $`v_p(p)=1`$. Every root $`\gamma`$ of $`W`$ reducing to $`x`$ satisfies $`0<v_p(\gamma-a)<1`$.

In a single squarefree layer take the distinct monic irreducible factors $`P_j`$ over $`\mathbb Q_p`$ whose roots reduce to $`x`$. The $`d_j=\deg P_j`$ roots in each factor have the same valuation $`t_j=v_p(\gamma-a)`$. The integer $`k_j=v_p(P_j(a))=d_jt_j`$ satisfies $`1\le k_j\le d_j-1`$. Each pair of distinct roots has distance with valuation at least the smaller of their two valuations relative to $`a`$. Within the $`j`$th factor the squared Vandermonde therefore contributes valuation at least $`(d_j-1)k_j\ge k_j^2`$. Between different factors $`j,l`$ it contributes at least $`2d_jd_l\min(t_j,t_l)\ge 2k_jk_l`$. All remaining pairs have nonnegative valuation by integrality. Consequently,
```math
       v_p(\mathrm{disc}(D_i))\ge v_p(D_i(a))^2.                         \tag{3}
```
The nonnegative integers $`v_p(D_i(a))`$ sum to $`r-1`$, and exactly $`M_x`$ are positive. Cauchy–Schwarz proves the first inequality in (2). The ordinary Vandermonde determinant bound for a monic squarefree polynomial of degree $`d`$ is $`|\mathrm{disc}(D)|\le d^d M(D)^{2d-2}`$, where $`M`$ is Mahler measure. Each $`M(D_i)\le M(W)\le\sqrt k`$ by Jensen's inequality and the coefficient two-norm. The sum of the degrees is at most $`m-1`$. This proves (2). For a fixed word one may also sum $`(r-1)^2\ln p/M_x`$ over distinct witnessed pairs $`(p,x)`$, allowing a different precision at each pair. At one prime the root pairs used for distinct residues are disjoint in each Vandermonde, and across primes the charges divide the same integer discriminants. [The fixed-precision discriminant census, (1)](the-width-of-a-single-collision-with-no-prime-square-lift.md#counting-the-multipliers-where-one-word-can-work)

If $`m<\varphi(q)`$, all factors marked at $`x`$ are nontorsion. Indeed a root of a reduced cyclotomic polynomial of index $`l`$ has order dividing $`l`$, so its degree in characteristic zero is $`\varphi(l)\ge\varphi(q)`$. Dobrowolski's bound on a nontorsion unit of degree at most $`m`$, and the measure budget $`\ln M(W)\le\tfrac12\ln k`$, give $`M_x\ll\ln(2k) F(m)`$. Under Lehmer they give $`M_x\ll\ln(2k)`$. To obtain (1), widths larger than $`Q^{2B+2}`$ already suffice for the lower estimate. At smaller widths $`\varphi(q)\ge\sqrt{q/2}>Q^{2B+2}`$ for large $`p`$, while $`\ln(2m)\ll_B\ln(2Q)`$ and $`F(m)\ll_B F(Q)`$. When $`M_x=1`$ the sharper estimate follows directly from (2). [Dobrowolski's degree bound](https://doi.org/10.4064/aa-34-4-391-401)

## When the word certifies growth at the original multiplier

One further observation is available from the same word. Suppose its reduction has **exact** multiplicity $`r`$ at $`x`$, which means that its $`r`$th Hasse derivative is nonzero there. Put $`n=\lceil\log_2 p\rceil`$ and let $`b_n(x)`$ be the largest number of original positions on which all binary subsums of the powers of $`x`$ are distinct. At every sufficiently large prime with $`q>\sqrt p`$,
```math
 b_n(x)\gg \min\left\{n,
       \frac{(r-1)Q}{\ln(2k)+m/n},
       \frac{(r-1)^2Q}{\ln(2n)}\right\}.                                \tag{4}
```
For example, if $`r\ge\ln(2n)`$ and a witness of this exact multiplicity fits in $`m\le A r n`$, $`A\ge1`$, then $`b_n(x)\gg n/A`$. The original width permits at least $`2^{b_n(x)}`$ different endpoints, and each ordinary endpoint has probability at most $`2^{-b_n(x)}`$ by conditioning on the other bits. This is a certificate at the individual prime. Estimate (1) limits the precisions at which a word of the stated width can exist.

Write $`b=b_n(x)`$. For $`b/n`$ small the original-rank inverse theorem supplies a monic irreducible nontorsion unit polynomial $`P`$ reducing to zero at $`x`$ with $`d=\deg P\ll b`$ and $`H=\ln M(P)\ll b/n`$. Choose a root $`\alpha`$ and a prime ideal $`\mathfrak p`$ above $`p`$ where $`\alpha`$ reduces to $`x`$. If $`P\nmid W`$, then $`W(\alpha)`$ is nonzero and lies in $`\mathfrak p^{r-1}`$. Indeed the constant Hasse term has $`p`$-valuation $`r-1`$, the $`j`$th coefficient of $`W(a+T)`$ is divisible by $`p^{r-j}`$ for $`1\le j<r`$ and $`\alpha-a\in\mathfrak p`$. All terms of order at least $`r`$ lie in $`\mathfrak p^r`$. The absolute norm is thus divisible by $`p^{r-1}`$, while its archimedean bound is $`k^d e^{(m-1)H}`$. This gives the middle term in (4). [The source at the measured dissociated rank, (1)](how-many-algebraic-sources-can-explain-a-small-dissociated-rank.md)

If $`P\mid W`$, the marked $`p`$-adic factors of the entire word have total degree exactly $`r`$, counted with their multiplicities. Their constant valuations after translation sum to $`r-1`$. Each local irreducible of degree $`d_j`$ contributes at most $`d_j-1`$ to this sum, also when counted as a repeated factor. Thus there is just one marked local factor, occurring once. It belongs to $`P`$, so $`v_p(P(a))=r-1`$. Applying (3) directly to the squarefree polynomial $`P`$ gives $`(r-1)^2Q\le d\ln d+2(d-1)H`$. This yields the last term of (4). When $`b/n`$ is bounded below the first term in (4) suffices.
