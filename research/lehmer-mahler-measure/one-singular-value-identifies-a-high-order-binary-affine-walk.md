# One singular value identifies a high-order binary affine walk

On functions on $`\mathbb F_p`$ consider the directed two-edge walk $`P_x f(u)=(f(xu)+f(xu+1))/2`$. For $`p>3`$ let $`G=\mathbb F_p^\times/\{\pm1\}`$, denote the class of $`x`$ by $`\bar x`$, and let $`q`$ be its order in $`G`$. If $`2\le t\le q-2`$, then for **every** competing multiplier $`y\ne0`$,

```math
 P_x^t,\ P_y^t\text{ share a singular value on mean-zero functions}
   \quad\Longleftrightarrow\quad y\in\{x,-x,x^{-1},-x^{-1}\}.          \tag{1}
```

In the four cases on the right their entire singular spectra agree. The statement holds at every prime, with no assumption on the order of the competitor. The constant functions contribute the same singular value one to every walk.

For comparison, when $`x`$ is a primitive root all the nonconstant eigenvalues of $`P_x`$ are one half times the $`(p-1)`$st roots of unity. In the additive character basis, $`P_x`$ shifts $`h\mapsto xh`$ with weight $`(1+\zeta^h)/2`$, where $`\zeta=\exp(2\pi i/p)`$. A primitive multiplier traverses all nonzero frequencies, and their weight product is $`2^{-(p-1)}`$ by $`\prod_{h=1}^{p-1}(1+\zeta^h)=1`$. At $`p=29`$, for instance, $`2`$ and $`3`$ are primitive and yield respectively $`29`$ and $`22`$ distinct five-bit sums. Their nonconstant eigenvalue lists are identical and their time-five nonconstant singular-value lists are disjoint.

At time two the same identification holds for **all** orders and odd primes by a direct computation. Write $`a=h`$, $`b=hx`$. Sixteen times the squared singular value is the evaluation at $`\zeta`$ of $`(2+T^a+T^{-a})(2+T^b+T^{-b})`$. If two such products agree there, their representatives of degree below $`p`$ in $`\mathbb Z[T]/(T^p-1)`$ differ by a constant multiple of $`1+\cdots+T^{p-1}`$. They also agree at one, so that multiple vanishes. Reduction modulo two leaves the four terms at $`\pm(a+b),\pm(a-b)`$. For $`a\ne\pm b`$ they form two distinct nonzero opposite pairs; choosing a representative of each, then taking their half-sum and half-difference, recovers the sign classes of $`a,b`$ up to permutation. For $`a=\pm b`$ the central terms cancel and only $`\pm2a`$ remain, so a matching pair must also have its two sites equal up to sign. This includes $`p=3`$, where every multiplier is $`\pm1`$. In either case the ratio is recovered up to sign and inversion.

## From one magnitude to a set of powers

For $`a\in G`$ set $`L(a)=|1-\zeta^j|`$ for either representative $`j`$ of $`a`$. Denote multiplication of indices by $`c\in G`$ on integer multiplicity functions by $`\tau_c`$. If $`A`$ is the multiset of the $`t`$ sign classes $`\bar h\bar x^i`$ for $`0\le i<t`$, let $`m_A`$ be its multiplicity function. The nonprincipal singular value at frequency $`h\ne0`$ is

```math
 s_x(h)=2^{-t}\prod_{0\le i\lt t}|1+\zeta^{h x^i}|
       =2^{-t}\prod_{a\in G}L(a)^{(\tau_{\bar2}-I)m_A(a)}.            \tag{2}
```

The first equality follows by taking the modulus of the weighted shift along the $`t`$ steps, and the second from $`(1-z)(1+z)=1-z^2`$. All these values are strictly between zero and one.

Franz's independence lemma in prime conductor gives the exact implication needed here: if integers $`w(a)`$ sum to zero over $`G`$ and $`\prod L(a)^{w(a)}=1`$, then every $`w(a)=0`$. To apply the lemma in its usual form, square the product and give both representatives $`j,-j`$ exponent $`w(\bar j)`$. Their factors $`(\zeta^j-1)(\zeta^{-j}-1)`$ equal $`L(\bar j)^2`$. This identity remains true at every nontrivial $`p`$th root by Galois conjugacy; the lifted exponents are symmetric and sum to zero. These are exactly the hypotheses of the lemma. [Franz, *Über die Torsion einer Überdeckung*](https://doi.org/10.1515/crll.1935.173.245) · [Massuyeau, Lemma 5.8](https://www.numdam.org/item/10.5802/ambp.294.pdf#page=31)

Consequently equal singular values for two multisets $`A,B`$ are equivalent to $`m_A-m_B`$ being constant on cosets of $`K=\langle\bar2\rangle`$. This subgroup has order $`e\ge2`$ since $`p>3`$. Under (1), $`A`$ is an arc of $`t`$ consecutive distinct sites in a coset of $`H=\langle\bar x\rangle`$. Put $`J=\langle\bar y\rangle`$. If the difference were nonzero, its total mass zero would give a positive and a negative entry. Constancy on $`K`$-cosets would force a full $`K`$-coset in $`A`$ and one in the support of $`B`$. Hence $`K\subseteq H\cap J`$.

Write $`m=q/e`$. In the ordering by $`\bar x`$ a $`K`$-coset occurs every $`m`$ positions. Since $`A`$ contains a full coset, its omitted arc has length $`2\le q-t<m`$. Two consecutive omitted sites therefore occupy distinct $`K`$-cosets, each with exactly $`e-1`$ sites in $`A`$. In each of these cosets $`m_A-m_B\le0`$ at the missing site and hence throughout. As $`e\ge2`$, the support of $`B`$ meets both cosets. A quotient of two such points belongs to $`J`$ and to $`\bar x K`$, giving $`\bar x\in J`$. Thus $`H\subseteq J`$. Strict containment would give $`|J|\ge2q`$. An arc containing a full $`K`$-coset in $`J`$ needs at least $`|J|-|J|/e+1>|J|/2`$ sites, whereas $`B`$ would have only $`t<q`$ sites. This proves $`H=J`$.

Now $`A,B`$ are sets in the same $`H`$-coset, since $`B`$ meets the two partially occupied cosets above. Positive and negative entries would force one $`K`$-coset full in $`A`$ and another empty there. But the occupancies of the $`K`$-cosets in a consecutive arc differ by at most one, whereas $`e\ge2`$. Hence $`A=B`$ as multisets, in particular $`B`$ has distinct sites.

Pairwise quotients of the matched sets generate both $`\langle\bar x\rangle`$ and $`\langle\bar y\rangle`$, since both first steps occur. Write $`\bar y=\bar x^a`$. In an interval of $`t`$ sites on a $`q`$-cycle the number lost when shifting by $`a`$ is

```math
       |A\setminus\bar y A|=\min\{a,q-a,t,q-t\},\qquad 0\le a\lt q.    \tag{3}
```

Indeed the overlap is $`(t-a)_++(t-q+a)_+`$. In the ordering by $`\bar y`$ a one-step shift loses exactly one site. Hence (3) forces $`a=1`$ or $`q-1`$. Conversely changing the sign leaves the sign classes fixed, and reversing the progression translates its exponent interval; both changes only permute the singular values. This proves (1).

## All times for primitive generators and exact multiplicity

Suppose both $`\bar x,\bar y`$ generate $`G`$, put $`N=(p-1)/2`$, and set $`r=t\bmod N`$. Complete periods add the same constant multiplicity function and can be removed from both lists in (2). If $`2\le r\le N-2`$, the result just proved at width $`r`$ gives (1). At $`r=1`$ or $`N-1`$ all primitive generators give the same singular spectrum, since the remaining arcs are singletons or complements of singletons. At $`r=0`$ every nonprincipal singular value equals $`2^{-t}`$.

For arbitrary $`x`$ and $`t\ge1`$, the multiplicity of **each distinct** nonprincipal singular value is

```math
 \begin{cases}
 2,&q\nmid t,
 \\p-1,&q\mid t,\quad \bar2\in H,
 \\2q,&q\mid t,\quad \bar2\notin H .
 \end{cases}                                                           \tag{4}
```

In fact the multiplicity is twice the size of the stabilizer in $`G`$ of $`b=(\tau_{\bar2}-I)m_A`$, by (2) and Franz's lemma. For $`q\nmid t`$ apply any faithful character $`\chi`$ of the cyclic group $`G`$ to this signed sum. The result is a unit scalar times $`(\chi(\bar2)-1)\sum_{i<t}\chi(\bar x)^i\ne0`$. Thus a stabilizer must lie in the kernel of $`\chi`$, which is trivial. For $`q\mid t`$ the signed multiplicity is zero when $`\bar2\in H`$, and otherwise it is a nonzero constant times the difference of two distinct coset indicators, with stabilizer $`H`$. At $`p=3`$ the two nonzero frequencies both give $`2^{-t}`$; at $`p=2`$ the unique nonzero frequency gives zero. Formula (4) counts exact equalities of values. Bounding how many distinct values exceed a prescribed threshold remains a separate magnitude estimate.
