# Many primitive residues of controlled size and their local ring lifts

Let $`\alpha`$ be a nontorsion algebraic unit of degree $`d`$ with $`0\lt H=\ln M(\alpha)\le1`$, and put $`O=\mathbb Z[\alpha]`$. There are absolute constants $`C,c\gt0`$ such that for $`A,Q\ge1`$ and $`X=\lceil C(AQ+d/H)\rceil`$, at least $`cX`$ distinct integers $`t\in[X,2X]`$ occur as the multiplicative order of a reduction of $`\alpha`$ in a residue field $`k`$ of $`O`$ satisfying

```math
       \varphi(t)\gt AQ,\qquad \ln|k|\le 2XH+d\ln2\ll AHQ+d .            \tag{1}
```

Different orders give different maximal ideals. The residue degrees can vary. The upper bound on field size will give the step size in the local quotient construction below.

## Counting primitive contributions across one interval of orders

Let $`N`$ be the norm from $`K=\mathbb Q(\alpha)`$ and $`R_t=|N(\Phi_t(\alpha))|`$. This is a positive integer. Since $`\Phi_t`$ divides $`T^t-1`$, we have $`\ln R_t\le tH+d\ln2`$. The bounded-period index estimate gives

```math
 \sum_{X\le t\le 2X}\ln R_t
       =H\sum_{X\le t\le 2X}\varphi(t)+O(d(1+H)X).
```

By the summatory totient estimate this is at least $`c_0HX^2`$ when $`HX\ge C_0d`$. Expanding $`n/\varphi(n)`$ over squarefree divisors gives $`\sum_{n\le2X}n/\varphi(n)\le2X\prod_\ell(1+1/[\ell(\ell-1)])`$, with the product over primes. Hence at most $`O(AQ)`$ orders in the interval have $`\varphi(t)\le AQ`$. [Bounded-period index, (1)](how-much-of-a-binary-word-survives-all-bounded-period-reductions.md#two-degree-uniform-bounds-for-the-joint-index)

Factor norms in the maximal order of $`K`$. At a prime ideal $`\mathfrak p`$ above $`\ell`$ normalize the valuation by $`v(\ell)=1`$, let $`e,f`$ be its ramification index and residue degree, and put $`t_0=\mathop{\mathrm{ord}}(\alpha\bmod\mathfrak p)`$. A contribution to $`\ln R_t`$ at $`\mathfrak p`$ requires $`t=t_0\ell^a`$ for some integer $`a\ge0`$. Indeed for $`\ell\nmid h`$ the roots of $`\Phi_{h\ell^a}`$ in characteristic $`\ell`$ have exact order $`h`$. The contribution is primitive when $`a=0`$. For $`a\ge1`$ put $`y=\alpha^{t_0\ell^{a-1}}-1`$. The cyclotomic factorization gives

```math
   v(\Phi_{t_0\ell^a}(\alpha))=v((1+y)^\ell-1)-v(y).
```

All factors with prime-to-$`\ell`$ part strictly dividing $`t_0`$ are local units. Unless $`v(y)=1/(\ell-1)`$, the lowest term of the binomial expansion is unique and the displayed difference equals $`\min(1,(\ell-1)v(y))\le1`$. At equality the valuation can jump further. The valuations of successive $`y`$ strictly increase, so equality occurs at most once at $`\mathfrak p`$. If it occurs at $`a`$, all earlier steps multiplied the valuation by $`\ell`$. Thus $`v(\alpha^{t_0}-1)=1/\varphi(\ell^a)`$ and $`\varphi(\ell^a)\mid e`$. Also $`t_0\le\ell^f-1`$.

Call an order critical if this equality occurs at some prime ideal. There are $`O(d)`$ critical orders in $`[X,2X]`$, even counting the pairs $`(\ell,\mathfrak p)`$ that supply them. First suppose $`\ell\le\sqrt{2X}`$ and $`\ell^a\le\sqrt X`$. Then $`t_0\ge\sqrt X`$, so $`ef\ge(\ell-1)\ln X/(2\ln\ell)`$. Since $`\sum_{\mathfrak p\mid\ell}ef=d`$, the number of pairs in this range is at most

```math
         \frac{2d}{\ln X}
           \sum_{\ell\le\sqrt{2X}}\frac{\ln\ell}{\ell-1}\ll d .
```

The prime-sum bound follows by partial summation from the Chebyshev estimate. For $`\ell\le\sqrt{2X}`$ with $`\ell^a\gt\sqrt X`$, we have $`e\ge\varphi(\ell^a)\gt\sqrt X/2`$. Summing over at most $`\sqrt{2X}`$ primes again gives $`O(d)`$ pairs. Finally, $`\ell\gt\sqrt{2X}`$ implies $`a=1`$ and $`\ell-1\le e\le d`$. Since $`X\ge d`$, partial summation gives $`\sum_{\sqrt{2X}\lt\ell\le d+1}1/(\ell-1)=O(1)`$. This contributes $`O(d)`$ pairs and completes the count, including residue characteristic two.

Outside the critical orders, the total imprimitive contribution to log norms in the interval is $`O(dX)`$. For a fixed prime ideal over $`\ell\le2X`$ there are at most two possible exponents $`a\ge1`$, since successive orders differ by a factor of $`\ell\ge2`$. Each contributes at most $`ef\ln\ell`$. Sum first over the prime ideals and then use $`\sum_{\ell\le2X}\ln\ell\ll X`$.

Removing the entire log norms of the small-totient and critical orders costs $`O((AQ+d)(2XH+d))`$. Subtracting the remaining imprimitive contribution costs $`O(dX)`$. Choosing the absolute $`C`$ in $`X`$ sufficiently large leaves at least $`c_0HX^2/2`$ of primitive contribution. Each individual log norm is at most $`2XH+d\ln2`$, giving at least $`cX`$ distinct orders. At a primitive $`\mathfrak p`$ the order is exactly $`t`$. Contract $`\mathfrak p`$ to $`O`$ to obtain the generated residue field $`k=\mathbb F_\ell[\alpha\bmod\mathfrak p]`$. The inclusion $`\Phi_t(\alpha)O\subseteq\mathfrak p\cap O`$ gives $`\ln|k|\le\ln R_t`$, proving (1).

## Thickening one residue in the power order

Write $`\mathfrak q=\mathfrak p\cap O`$ and $`\sigma=\ln|k|`$. For every integer $`b\ge1`$ the order $`O`$ has a $`\mathfrak q`$-primary quotient $`U`$ of cardinality $`|k|^b`$. The localization $`O_{\mathfrak q}`$ is a one-dimensional Noetherian local domain with nonzero maximal ideal. Each graded piece $`\mathfrak q^jO_{\mathfrak q}/\mathfrak q^{j+1}O_{\mathfrak q}`$ is nonzero by Nakayama's lemma and finite-dimensional over $`k`$. Thus the rings $`O/\mathfrak q^j`$ have arbitrarily large finite composition length, with $`k`$ as their only simple module up to isomorphism. A composition series of the regular module gives a quotient ring of every preceding length. Its generator $`u`$, the image of $`\alpha`$, is a unit whose order is divisible by $`t`$.

If $`\sigma\lt Q`$, take $`b=\lceil Q/\sigma\rceil-1`$. For an absolute constant $`C'`$, the resulting local ring satisfies

```math
 Q-C'(AHQ+d)\le Q-\sigma\le\ln|U|\lt Q,\qquad
 \varphi(\mathop{\mathrm{ord}}_U u)\ge\varphi(t)\gt AQ.                    \tag{2}
```

Here the totient is monotone under divisibility. At the sole residue field the marked order is precisely $`t`$. Thus the ring passes the strengthened eligibility test requiring $`\varphi(\mathop{\mathrm{ord}}(\bar u))\gt A\ln|U|`$ at every residue field. The construction uses quotients of the native order at the chosen maximal ideal.

## What a smaller-ring bound yields for the original word

Let $`p=e^Q`$ be a prime, $`m=\lceil\log_2p\rceil`$, and let $`E_j(z)`$ denote minus the logarithm of the probability that two independent fair binary words of width $`j`$ agree at $`z`$. Suppose $`x\in\mathbb F_p^\times`$ has order greater than $`\sqrt p`$ and the marked irreducible source $`\alpha`$ satisfies $`E_m(x)+\Delta\ge E_m(\alpha)`$. If every smaller eligible monogenic ring $`V`$ with marked unit generator $`v`$ has $`E_{\lceil\log_2|V|\rceil}(v)\ge c_*\ln|V|`$ for some $`c_*\ge0`$, then whenever $`C'(AH+d/Q)\lt1`$ one has

```math
                 E_m(x)+\Delta\ge c_*[Q-C'(AHQ+d)].                     \tag{3}
```

In fact the natural width of $`U`$ is at most $`m`$. Reducing the native prefix to $`U`$ and appending independent bits gives $`E_m(\alpha)\ge E_{\lceil\log_2|U|\rceil}(u)`$. At an original slow mark with $`h=E_m(x)/m`$ the every-prime comparison gives $`H\ll h`$ and $`d\ll mh/\ln(2+1/h)`$, so the relative loss in log size is $`O_A(h)`$. If $`d\ln m+(m-1)H\lt Q`$, every nonzero native signed-word difference has absolute norm less than $`p`$. The original partition is then faithful, $`\Delta=0`$, and the same comparison holds for log support given the corresponding smaller-ring support bound. [Every-prime comparison for the selected polynomial](how-much-an-added-block-reduces-collision-at-a-slow-prime-multiplier.md#paying-for-the-degree-of-the-selected-polynomial)

For a chain of decreasing log sizes $`Q_0,\ldots,Q_r`$, pure entropy transfers $`E_i\ge E_{i+1}`$ give rate factors $`Q_{i+1}/Q_i`$ whose product is $`Q_r/Q_0`$. Even with zero transfer error, a bound proportional to a bounded terminal log size supplies only a bounded lower bound at the initial ring. To propagate a rate $`c`$ through a step with transfer error $`\Delta_i`$, an independent entropy gain of $`c(Q_i-Q_{i+1})+\Delta_i`$ suffices. More generally the gains can pay these costs cumulatively along the chain.

## Which residue fields distinguish two native words

Choose one maximal ideal $`\mathfrak q_t`$ for each of the $`\ge cX`$ orders from (1). If two width-$`m`$ binary words have distinct values at $`\alpha`$ and differ at $`s`$ sites, the number $`B`$ of these fields on which they agree satisfies

```math
 B\ln(X+1)\le (m-1)H+d\ln s .                                      \tag{4}
```

Indeed their difference $`W`$ has $`s`$ nonzero coefficients of modulus one. The principal ideal $`W(\alpha)O`$ lies in every agreeing maximal ideal and hence in their product, by comaximality. Its index $`|N(W(\alpha))|`$ is therefore divisible by the product of their residue-field sizes. Each size is at least $`t+1\ge X+1`$. At every embedding $`\sigma`$ we have $`|W(\sigma\alpha)|\le s\max(1,|\sigma\alpha|)^{m-1}`$. Taking the norm proves (4).

At the original width $`m=\lceil Q/\ln2\rceil`$, the agreement fraction is $`O(H(1+\ln s)/\ln(X+1))`$, since $`m\ll X`$ and $`d\le HX/C`$. In particular it is $`O(H)`$ uniformly over all pairs. Any set of more than $`((m-1)H+d\ln m)/\ln(X+1)`$ selected fields determines the entire native binary equality partition. This recovery uses the same word in every field.
