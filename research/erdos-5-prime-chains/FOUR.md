# Four prescribed locations for normalized prime gaps

OpenAI Codex and Cinna Davis, 26 December 2026

Let $`d_n=p_{n+1}-p_n`$. Given four distinct real numbers $`\beta_1\lt \cdots\lt \beta_4`$ and $`\epsilon>0`$, there is a constant $`c>0`$ such that for every sufficiently large $`X`$ at least $`cX/\log X`$ primes $`p_n`$ in $`(X,2X]`$ satisfy
```math
 \min_{1\le i\lt j\le4}
 \left|\frac{d_n}{\log X}-(\beta_j-\beta_i)\right|\lt \epsilon .
```
The witnessing difference can vary with $`n`$. In particular, the support of every subsequential weak limit of these empirical gap distributions meets the differences of the four points. Whether one can prescribe just a single difference remains open in Erdős problem 5, https://www.erdosproblems.com/5 .

We use the definitions and moment bounds of the companion proof on chains. Write $`L=\log X`$, let $`E`$ average over integers $`X\lt u\le2X`$, and write $`W=Z^2/w`$ for its weight. We will prove the following stronger bound on the second factorial moment in a union of cells $`H`$ in one region $`R`$, for any fixed families satisfying $`2\sum_R\rho_R\lt 10^{-6}`$.
```math
 \limsup_{X\to\infty} E[W Y_H(Y_H-1)]
 \le K_0 b_H^2\frac{\|A^2 f_R\|_{\lambda_R}^2}{w_R},
 \qquad K_0=4-\frac{1}{40000}.
```
Here $`Y_H`$ counts prime shifts in $`H`$, $`b_H`$ is the normalized length of $`H`$, and $`A`$ is the deletion operator of the chain proof. The strict improvement over 4 permits the four locations above and $`8m^2`$ locations for $`m`$ consecutive gaps.

Merikoski proved the four-point conclusion for ordinary limit points. We use Chen's inequality in the form suggested by Merikoski's argument and the linear sieve in Lemma 14 of Jori Merikoski, *Limit points of normalized prime gaps*, §§3 and 6, https://arxiv.org/pdf/1811.03008v3 . The correction in §6 explains why a common divisor in two sieve conditions needs special care. We handle the small primes separately and choose a narrow range of medium primes so that congruence counting with two Selberg squares suffices for the term with three factors. Our references to Proposition 5.1, Lemmas 5.2–5.4 and formulas (13)–(29) are to OpenAI, *Positive lower density of large prime gaps*, §5, https://raw.githubusercontent.com/openai/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026/main.pdf .

## A level of distribution for the weight with two shifts deleted

Let $`v,z`$ range over ordered distinct elements of $`H\subseteq R`$. Define $`Z'_{v,z}`$ by replacing the factor $`Z_R(f_R)`$ in $`Z`$ by $`Z_{R\setminus\{v,z\}}(A^2 f_R)`$ and set
```math
 B_{v,z}=\frac{(Z'_{v,z})^2}{w},\qquad
 M_H=b_H^2\frac{\|A^2 f_R\|_{\lambda_R}^2}{w_R}.
```
All shifts in the expansion of $`B_{v,z}`$ differ from $`v,z`$. With $`\rho=\sum_R\rho_R`$, fix a number $`\theta>0`$ satisfying $`\theta+2\rho\lt 1/2`$. Put $`D=X^\theta`$, $`T=L^8`$, $`P(y)=\prod_{p\le y}p`$, and $`V(y)=\prod_{p\le y}(1-1/p)`$. For each squarefree $`d`$ coprime to $`P(T)`$ put
```math
 A_d=\sum_{v\ne z} E\left[
        B_{v,z}\frac{\vartheta(u+v)}L
        1_{(u+z,P(T))=1}\,1_{d\mid u+z}
      \right].
```
Here and below $`\vartheta(n)=(\log n)1_{\mathbb P}(n)`$. We claim
```math
 A_1= L V(T)(M_H+o(1)),\qquad
 \sum_{\substack{d\le D,\ d\ \mathrm{squarefree}\\(d,P(T))=1}}
 2^{\omega(d)}\left|A_d-\frac{A_1}{\varphi(d)}\right|=o(1).
```

To prove the claim, use the even and odd Bonferroni truncations at two consecutive orders around $`(\log L)^2`$ for the condition of coprimality to $`P(T)`$. They bound the original sum on opposite sides because $`B_{v,z}\vartheta(u+v)`$ is nonnegative. Each truncation introduces one squarefree divisor $`e`$ of $`P(T)`$, coefficient $`\mu(e)`$, and the condition $`e\mid u+z`$. Its size is at most $`\exp(O((\log L)^3))=X^{o(1)}`$.

Expand each truncation by the fixed patterns of the original divisor coordinates. With $`j`$ such coordinates, the combined modulus $`q`$ is the least common multiple of their divisors, $`d`$ and $`e`$. It is squarefree and at most $`X^{2\rho+\theta+o(1)}`$. Use the marked residue-class calculation in Lemma 5.3 of OpenAI, treating the $`d,e`$ congruences as additional requirements. The density for each allowed assignment of divisors is $`1/\varphi(q)`$. Inconsistent or nonreduced assignments contribute zero. The sum of the arithmetic errors, even after taking absolute values and summing over $`d`$ with weight $`2^{\omega(d)}`$, is $`O_A(L^{-A})`$ for every fixed $`A`$. In fact each prime of $`q`$ can be assigned to a subset of $`j+2`$ slots, so including the weight costs at most $`(2^{j+3})^{\omega(q)}`$. Lemma 5.2 applies with this constant and a level fixed strictly between $`2\rho+\theta`$ and $`1/2`$. There are only a fixed power of $`L`$ choices of shifts, which can be absorbed by increasing $`A`$.

In the density sums one can now remove the truncation on $`e`$, again with total error $`O_A(L^{-A})`$ for any fixed $`A`$. To see this, take absolute values, bound all test functions by constants and keep only moduli with prime factors at most $`X`$ as forced by support, $`d\le D`$, and $`e\mid P(T)`$. An extra factor $`2^{\omega(e)}`$ costs at most another fixed constant per prime in
```math
 \prod_{p\le X}\left(1+\frac{C_j}{p-1}\right)\ll_j L^{O_j(1)}.
```
The tail then gains $`2^{-(\log L)^2+O(1)}`$. The two bounding sums thus have the same untruncated density up to summable errors. This also controls the absolute errors for the original $`A_d`$ because it lies between those sums, separately for every $`d`$.

For clarity we give the local calculation for this density. Suppose there are $`t`$ distinct shifts in the divisor coordinates, besides $`v,z`$. Use the Fourier inversion (25) of OpenAI for the original test functions and let $`\mathbf z`$ denote the Fourier exponents, unrelated to the integer shift $`z`$. As in that proof, an occurrence of a nonempty subset $`S`$ of the slots at $`p`$ has coefficient $`(-1)^{|S|}p^{-\mathbf z_S}`$. These selections must all impose the same residue, different from $`-v`$ for $`u`$.

* For $`p\le T`$, summing the two choices for $`p\mid e`$ has the effect of excluding the residue $`-z`$ as well. More explicitly, start the local factor with $`1-1_{p\nmid(v-z)}/(p-1)`$, then add $`(-1)^{|S|}p^{-\mathbf z_S}/(p-1)`$ for each nonempty consistent selection whose residue differs from both $`-v`$ and $`-z`$. This follows by cancellation of the assignments using the forbidden residue. At zero the factor is $`(p-\nu_p)/(p-1)`$, where $`\nu_p`$ counts residues of all $`t+2`$ shifts. Extract the factor $`1-1/p`$ here, for a total factor $`V(T)`$ over these primes.
* For $`p>T`$ all distinct shifts have distinct residues because they are $`O(L)`$. If $`p\mid d`$ the local factor is exactly $`1/(p-1)`$, since no original divisor slot can then use $`p`$. Otherwise it is the usual marked factor $`P_p(\mathbf z)`$ of OpenAI, with the original $`t`$ shifts and $`v`$. Thus after extracting $`1/\varphi(d)`$ the effect of $`p\mid d`$ is to replace $`P_p`$ by 1.

After extracting $`V(T)/\varphi(d)`$, the absolute convergence argument (26) still works. At $`p\le T`$ the cost per prime is $`1+O_j(1/p)`$, hence a fixed power of $`\log T`$ in total. Beyond $`T`$ the original bound applies. Frequencies larger than $`\sqrt L`$ therefore contribute $`O_A(L^{-A})`$ for each fixed $`A`$ by Schwartz decay, uniformly in $`d`$.

On the remaining frequencies divide by the same pole factors $`B_p(\mathbf z)`$ as in (27), using only the original $`t`$ fibers. At every $`p\le T`$ the quotient at zero equals
```math
 (1-\nu_p/p)(1-1/p)^{-t-2}.
```
The segment estimate in the proof of (28) applies here unchanged. The quotient has modulus at most $`\exp(C_j/p)`$ and changes by $`O_j(L^{-1/2}\log(p)/p)`$, since the extra constant and the exclusion of residues do not increase the derivative bound except by a fixed factor. Consequently the product up to $`T`$ differs additively from its value at zero by $`O(L^{-1/2}(\log L)^{O_j(1)})`$, including when a factor at zero vanishes. For $`d=1`$, the tail beyond $`T`$ is $`1+O_j(1/T)`$ by (27), as is the tail of the singular series for all $`t+2`$ shifts. Formula (29) and integration give the density for each pattern when $`d=1`$ as
```math
 V(T)L^{-t}\left(
    \mathfrak S(\mathcal H)\mathcal C
    +O\left(L^{-1/2}(\log L)^{O_j(1)}\right)
 \right),
```
where $`\mathcal H`$ includes $`v,z`$ and the constant $`\mathcal C`$ is exactly (14) for the original slots. The same calculation for $`t=0`$ uses empty pole products and the original scalar.

For general $`d`$, compare the normalized integral directly with the one for $`d=1`$, **before** estimating it by its leading term. At each $`p\mid d`$ the change in the quotient is $`O_j(1/p)`$, and the partial products for $`p>T`$ stay bounded since $`\sum_{p\mid d}1/p\le\omega(d)/T=O(L/T)`$. Thus the change in the normalized density, after removing the factor $`V(T)/\varphi(d)`$, is
```math
 O\left(L^{-t}(\log L)^{O_j(1)}\frac{\omega(d)}T\right)+O_A(L^{-A}).
```
Here (29) bounds the integrated pole product by a constant times $`L^{-t}`$ using the polynomial growth of its frequency factors. The normalization and comparison in this order avoid multiplying the $`L^{-1/2}`$ relative error by the full sum over moduli.

There are $`O(L^{t+2})`$ assignments per pattern and a mark normalization $`1/L`$. Since the squarefree sum of $`2^{\omega(d)}/\varphi(d)`$ up to $`D`$ is $`O(L^2)`$ by its Euler product, the summed comparison costs at most $`O(L^4(\log L)^{O_j(1)}/T)+o(1)=o(1)`$. We may replace the density for $`d=1`$ by $`A_1`$ using the arbitrary log savings above. Finally, summing the $`d=1`$ formula using Lemma 5.4 makes all single slots vanish and retains precisely the matched subsets, with $`A^2 f_R`$ in place of $`f_R`$. The two extra shifts give the factor $`b_H^2 L^2`$ before the mark normalization. This proves both assertions of the claim.

## The contribution of pairs

Put $`h_0=1/100`$ and choose
```math
 \theta=\tfrac12-h_0^3,\qquad
 2\rho\lt h_0^3,\qquad
 \alpha=\frac{\theta}{3+h_0},\qquad
 \beta=(1+h_0)\alpha,\qquad Y=X^\alpha,\quad Z_0=X^\beta .
```
For an integer $`n`$ let $`k(n)`$ count its distinct prime factors in $`(Y,Z_0]`$. On $`n>X`$ we have
```math
 1_{\mathbb P}(n)\le
 1_{(n,P(Y))=1}
 \left(1-\frac{k(n)}2+\frac12\binom{k(n)}3\right).
```
The bracket takes the values $`1,1/2,0,0`$ at $`k=0,1,2,3`$ and increases thereafter. Apply the bound to $`n=u+z`$. On the double-prime event the deletion identity is exact and $`\vartheta(u+v)/L\ge1`$. Thus $`E[W Y_H(Y_H-1)]\le S_1-S_2/2+S_3/2`$, where
```math
 S_i=\sum_{v\ne z} E\left[B_{v,z}\frac{\vartheta(u+v)}L 1_{(u+z,P(Y))=1}
      \,b_i(k(u+z))\right],\qquad
 b_1(j)=1,\quad b_2(j)=j,\quad b_3(j)=\binom j3.
```

For $`S_1`$ use the dimension-one upper linear sieve at level $`D`$ on the nonnegative sequence defining $`A_d`$. The sifting primes are $`T\lt p\le Y`$ with $`g(p)=1/(p-1)`$. For each $`Y\lt p\le Z_0`$ in $`S_2`$ restrict the same sequence to multiples of $`p`$ and use the lower sieve at level $`D/p`$, with the same sifting primes, main mass $`A_1/(p-1)`$, and discrepancies $`A_{pd}-A_1/\varphi(pd)`$. To use Merikoski's Lemma 14 literally, index a term by the product of the sifting primes dividing $`u+z`$ and put $`g=0`$ on all other primes. Then any remainder involving outside primes is zero. The dimension-one product hypothesis follows from Mertens' product estimate and $`(1-1/(p-1))/(1-1/p)=1-1/(p-1)^2`$ for $`p>T`$. The sum of all remainder costs is $`o(1)`$ by the distribution estimate above. Each squarefree modulus $`d`$ occurs at most $`\omega(d)`$ times in the second sieve.

Write $`s=3+h_0`$ and let $`F,f`$ denote the upper and lower linear sieve functions. Mertens' estimate gives
```math
 A_1\prod_{T\lt p\le Y}(1-g(p))
 =\frac{M_H+o(1)}{\alpha e^\gamma}.
```
Accordingly,
```math
 S_1-\frac{S_2}2
 \le
 \frac{M_H}{\alpha e^\gamma}
 \left(F(s)-\frac12\int_1^{1+h_0} f(s-u)\frac{du}{u}\right)+o(1).
```
The integral is the prime harmonic sum under $`p=X^{\alpha u}`$. Equivalently one may first partition $`[1,1+h_0]`$ into finitely many intervals $`[a,b]`$ and use the common lower level $`D/X^{\alpha b}`$ on each. Since the reciprocal-prime mass tends to $`\log(b/a)`$, continuity gives the displayed limiting bound by refining the fixed partition after the limit in $`X`$.

We only need the identities
```math
 F(3+h_0)=\frac{2e^\gamma}{3+h_0}
 \left(1+\int_0^{h_0}\frac{\log(1+x)}{2+x}\,dx\right),
 \qquad f(2+x)=\frac{2e^\gamma\log(1+x)}{2+x}
 \quad(0\le x\le h_0).
```
These follow from the initial values and delay equations preceding Merikoski's Lemma 14. The integral inside $`F`$ is at most $`h_0^2/4`$ since $`\log(1+x)\le x`$. For the lower sieve, put $`x=1+h_0-u`$ and use $`\log(1+x)\ge x/(1+h_0)`$ on $`[0,h_0]`$. This gives
```math
 \frac1{2e^\gamma}\int_1^{1+h_0}f(s-u)\frac{du}{u}
 =\int_0^{h_0}\frac{\log(1+x)}{(2+x)(1+h_0-x)}\,dx
 \ge\frac{h_0^2}{2(1+h_0)^2(2+h_0)} .
```
Since $`2/\theta\le4+9h_0^3`$, the upper-sieve coefficient of $`M_H`$ is at most $`(2/\theta)(1+h_0^2/4)\le4+h_0^2+10h_0^3`$. The subtracted lower-sieve coefficient is at least
```math
 \frac{3h_0^2}{(1+h_0)^2(2+h_0)}>1.46h_0^2 ,
```
using $`1/\alpha>6`$.

For $`S_3`$ use a smooth compactly supported function $`G`$ on $`\mathbb R`$ with $`G(0)=1`$, $`G(t)=0`$ for $`t\ge1/10`$ and $`c_G=\int_0^\infty |G'|^2\lt 11`$. Such a function is obtained by integrating a smooth approximation of the constant 10 on $`(0,1/10)`$ of total integral 1 and extending smoothly to the negative axis, as in the chain proof. We have $`\alpha>1/10`$, $`\beta\lt 0.168`$ and $`3\beta+2\rho+4/10\lt 1`$. On the event in $`S_3`$, both $`u+v`$ and $`u+z`$ have no prime factors up to $`X^{1/10}`$, so both detectors have value one. An upper bound up to a factor $`1+O(1/L)`$ results from replacing the normalized mark and the roughness condition by the two squared detectors. Expanding the binomial coefficient gives a sum over $`Y\lt p\lt q\lt r\le Z_0`$ of
```math
 \sum_{v\ne z} E\left[
 B_{v,z}D_G(u;\{v\})^2D_G(u;\{z\})^2\,1_{pqr\mid u+z}
 \right].
```
Every original divisor and every detector divisor is less than $`Y`$, hence coprime to $`pqr`$. For each compatible tuple the Chinese remainder theorem therefore divides the unrestricted density by $`pqr`$, up to $`O(1/X)`$ in the average. The same estimate compares with $`1/(pqr)`$ times the unrestricted actual average. The total error is
```math
 O\left(X^{-1+3\beta+2\rho+4/10} L^{O(1)}\right)=o(1),
```
using the product bound (24), the fixed patterns and $`O(L^{O(1)})`$ shifts. By the unmarked version of (13), (14) and Lemma 5.4 the unrestricted sum over $`v,z`$ equals $`c_G^2 M_H+o(1)`$. The two extra paired slots contribute exactly $`c_G^2`$. By Mertens' theorem the sum of $`1/(pqr)`$ over these triples is at most $`(\log(1+h_0)+o(1))^3/6`$. Consequently
```math
 S_3\le \frac{121}{6}\log^3(1+h_0)M_H+o(1).
```

The contribution of $`S_3/2`$ to the coefficient is at most $`11h_0^3`$. In total the coefficient is at most $`4-0.46h_0^2+21h_0^3=4-h_0^2/4`$. This yields
```math
 \limsup_{X\to\infty}E[W Y_H(Y_H-1)]\le K_0 M_H .
```
The fixed parameters $`h_0`$ and $`\theta`$ determine the support allowance. Choose the profiles within it and freeze them before taking $`X`$ to infinity. The error terms may depend on all these data.

## Consequences

Choose $`K_0\lt K\lt 4`$ in the counting argument of the chain proof. With $`r=\lfloor N/4\rfloor`$ we have $`rK\lt N`$. Thus on a positive proportion of translates the number $`Q`$ of occupied cells exceeds $`N/4`$ and no prime falls between the windows outside their union. For $`N=4`$ at least two cells are occupied. The last prime of one occupied cell and the first of the next occupied cell are consecutive, and their normalized gap is within $`\epsilon`$ of a prescribed difference for sufficiently narrow windows. A fixed first prime arises from $`O(\log X)`$ translates, yielding the stated lower count. Applying the closed-set inequality to the union of closed neighborhoods of the six differences gives the support assertion as in the chain proof.

For the chain of $`m`$ gaps, the necessary strict inequality $`2m^2K\lt N`$ holds at $`N=8m^2`$. The argument permits any integer $`N>2m^2K_0`$ by taking $`K`$ sufficiently close to $`K_0`$.
