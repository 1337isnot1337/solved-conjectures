# What primitive primary residues recover at a smaller ring budget

Let $`\alpha`$ be a nontorsion algebraic unit of degree $`d`$ with $`0\lt H=\ln M(\alpha)\le1`$, and let $`O=\mathbb Z[\alpha]`$. At width $`m`$ two independent fair binary words agree natively if they have the same value in $`O`$. An observation in a quotient ring can introduce additional agreements. We bound the probability of these agreements as a function of the log size spent on additional quotients. Equation (5) measures a resulting smaller ring at its own binary width. If an initial observation already distinguishes the native word values, all subsequent collision gains are zero.

Take $`A,Q\ge1`$ and $`X=\lceil C(AQ+d/H)\rceil`$ with the absolute constant from the primitive-residue theorem. For each $`t\in[X,2X]`$ with $`\varphi(t)\gt AQ`$, retain the product $`V_t`$ of the primary components of $`O/\Phi_t(\alpha)O`$ whose residue characteristic does not divide $`t`$. Put $`w_t=\ln|V_t|`$ and omit zero weights. For absolute $`c\gt0`$ one has

```math
           W=\sum_t w_t\ge cHX^2,\qquad
           0\lt w_t\le M=2XH+d\ln2.                                    \tag{1}
```

Indeed, the quotient has cardinality $`|N(\Phi_t(\alpha))|`$, where $`N`$ denotes the norm from $`\mathbb Q(\alpha)`$. Its additive primary decomposition is a ring product. The multiplicative order of its marked unit in residue characteristic $`\ell`$ is exactly the prime-to-$`\ell`$ part of $`t`$ after passing to any residue field. The retained factors therefore give the entire primitive log mass. The proof of the primitive-residue theorem gives the lower bound in (1) even after discarding its critical orders. The kernels of $`O\to V_t`$ for different $`t`$ are comaximal because their residue periods differ. [Primitive mass across one interval of orders](many-primitive-residues-of-controlled-size-and-their-local-ring-lifts.md#counting-primitive-contributions-across-one-interval-of-orders)

## The collision gain at a fixed word width

Let $`u_*`$ be the probability of native agreement at width $`m\ge1`$ and $`u`$ the agreement probability of any deterministic observation of the native values. When $`u\gt u_*`$, condition on two words agreeing in that observation and differing natively. For each $`t`$, let $`a_t`$ be the conditional probability that they agree in $`V_t`$. Then

```math
                   \sum_t w_t a_t\le B_m=(m-1)H+d\ln m.                \tag{2}
```

For a natively nonzero signed difference $`D`$ with $`s`$ nonzero coefficients, the product of the sizes of its agreeing quotients divides $`|N(D(\alpha))|`$ by comaximality. The logarithm of that norm is at most $`(m-1)H+d\ln s`$. Taking conditional expectations gives (2), and also permits using the conditional mean of $`\ln s`$ in place of $`\ln m`$. In particular, any one test with $`w_t\gt B_m`$ distinguishes every pair of distinct native values. After disjoint tests of total log size $`v`$ have been retained, a new test with $`w_t\gt B_m-v`$ distinguishes every remaining natively different pair. [The signed-norm bound for the same word](many-primitive-residues-of-controlled-size-and-their-local-ring-lifts.md#which-residue-fields-distinguish-two-native-words)

One period alone can preserve the whole partition. The proof of (1) applies to every integer period scale at least $`C(AQ+d/H)`$. Take $`Y=\lceil C'(AQ+(d+B_m)/H)\rceil`$ with a sufficiently large absolute $`C'`$. Applying (1) on $`[Y,2Y]`$ gives some $`V_t`$ with $`w_t\ge cHY^2/(Y+1)\gt B_m`$ among its at most $`Y+1`$ possible periods. It distinguishes every pair of distinct native word values at width $`m`$ and has log size $`w_t\ll AHQ+d+B_m`$. Its marked unit has order exactly $`t`$ since $`\Phi_t(\alpha)=0`$ in the quotient implies $`\alpha^t=1`$ there and each residue field has order $`t`$ for that unit. If $`w_t\lt Q`$, this gives a smaller eligible ring realizing the full native equality partition.

If $`\lambda\gt0`$ satisfies $`\sum_t w_t\exp(-\lambda w_t)\gt B_m`$, then at least one test has $`a_t\lt\exp(-\lambda w_t)`$. At its actual log cost $`w_t`$ it reduces the excess collision probability $`u-u_*`$ by this factor. Previously retained tests have $`a_t=1`$.

There is a uniform bound without knowing each cost. Suppose $`B_m\lt W`$ and previous tests have total log size $`v`$. Any surviving natively different pair has already spent $`v`$ of its log-norm budget. If $`v\lt B_m`$, the weighted average of the agreement probabilities of the remaining tests is at most $`(B_m-v)/(W-v)\le B_m/W`$. If $`v=B_m`$ the next positive test distinguishes all remaining pairs, and if $`v\gt B_m`$ every agreement is already native. Thus at most $`r`$ tests yield a single Chinese remainder observation with collision probability

```math
             u_r\le u_*+(u-u_*)(B_m/W)^r.                             \tag{3}
```

If fewer than $`r`$ tests exist, taking all of them is faithful by $`W\gt B_m`$. Their total log size is at most $`rM`$. When $`rM\lt Q`$ the resulting ring is smaller than $`e^Q`$, and every constituent residue field has marked order of totient exceeding $`AQ`$. To retain a previous ring as well, reserve its log size out of the total budget and take the image of the joint evaluation.

At $`m=\lceil Q/\ln2\rceil`$, one has $`B_m\ll HX\ln(2X)`$ since $`X\ge C\max(Q,d/H)`$. For sufficiently large $`Q`$, (3) gives

```math
 -\ln u_r\ge
 \min\!\left\{-\ln u_*,
  -\ln u+r[\ln X-\ln\ln(2X)-O(1)]\right\}-\ln2.                        \tag{4}
```

For fixed $`A`$, empty initial observation and $`H+d/Q\to0`$, taking $`r=\lfloor Q/(2M)\rfloor`$ guarantees a second entry in the minimum of size $`\gg_A\ln Q/(H+d/Q)`$. If the tests are exhausted earlier, the output already has the full native collision entropy.

## Measuring the smaller ring at its own natural width

Assume $`M\le Q/4`$ and start with the empty observation. Run (3) at the physical width $`m_0=\lceil Q/(2\ln2)\rceil`$ using $`r=\lfloor Q/(2M)\rfloor`$. The selected product costs at most $`Q/2`$. Refine it to an eligible quotient $`U`$ with $`Q-M\le\ln|U|\lt Q`$ as follows. Choose a maximal ideal $`\mathfrak q`$ of a retained local factor and put $`\sigma=\ln|O/\mathfrak q|\le M`$. If no test was required, start with any one of the available residues. The chosen $`\mathfrak q`$-primary ideal $`I`$ contains a power of $`\mathfrak q`$. Arbitrarily deep $`\mathfrak q`$-power quotients surject onto $`O/I`$. For each integer $`k\ge0`$, a composition series of $`I/\mathfrak q^j`$ at sufficiently large $`j`$ gives an ideal $`I'\subseteq I`$ increasing the local log size by exactly $`k\sigma`$. Refine this factor and keep all the others. Choosing the largest $`k`$ keeping total log size below $`Q`$ gives the claimed interval. All previous tests and all residue-field order conditions are preserved. [Composition lengths in the power order](many-primitive-residues-of-controlled-size-and-their-local-ring-lifts.md#thickening-one-residue-in-the-power-order)

Write $`E_j(\alpha)`$ for the native collision entropy at width $`j`$. It is nondecreasing and subadditive. Indeed convolution with an independent block cannot increase collision probability, while two disjoint blocks both returning to zero suffice for a joint return of the signed difference. Since $`m\le2m_0`$, we have $`E_{m_0}(\alpha)\ge E_m(\alpha)/2`$. The new ring has natural width $`m_U=\lceil\ln|U|/\ln2\rceil\ge m_0`$. Using (4) at $`m_0`$, where the same upper bound on the signed norm holds, gives for its marked unit $`u_U`$

```math
 E_{m_U}(u_U)\ge
 \min\!\left\{E_m(\alpha)/2,\,
          r[\ln X-\ln\ln(2X)-O(1)]\right\}-\ln2.                        \tag{5}
```

This estimate uses one strictly smaller ring at its own binary width. Its entropy lower bound is limited by the entropy of the original native word.

## Resolving individual primary layers

Split each $`V_t`$ into its local rings. Index their distinct maximal ideals by $`\mathfrak q`$, put $`\sigma_{\mathfrak q}=\ln|O/\mathfrak q|`$ and let $`a_{\mathfrak q}`$ be the length of that local component. A fixed composition series furnishes nested quotient tests of every length $`j=1,\ldots,a_{\mathfrak q}`$. Their log costs are $`j\sigma_{\mathfrak q}`$. For a single natively nonzero difference, the matching tests in each tower form an initial segment. Its length times $`\sigma_{\mathfrak q}`$ is charged once to the signed norm. If $`p_{\mathfrak q,j}`$ is the conditional probability of matching the level-$`j`$ test, the budget is

```math
          \sum_{\mathfrak q}\sigma_{\mathfrak q}
               \sum_{j=1}^{a_{\mathfrak q}}p_{\mathfrak q,j}
             \le B_m.                                                   \tag{6}
```

Suppose the current observation retains level $`i_{\mathfrak q}`$, possibly zero, at every component. Subtract $`\sum_{\mathfrak q}i_{\mathfrak q}\sigma_{\mathfrak q}`$ from the right of (6) and start the inner sums at $`j=i_{\mathfrak q}+1`$. Any $`\lambda\gt0`$ with

```math
 \sum_{\mathfrak q}\sigma_{\mathfrak q}
    \sum_{b=1}^{a_{\mathfrak q}-i_{\mathfrak q}}
             e^{-\lambda b\sigma_{\mathfrak q}}
  \gt B_m-\sum_{\mathfrak q}i_{\mathfrak q}\sigma_{\mathfrak q}
```

forces an upgrade of incremental cost $`b\sigma_{\mathfrak q}`$ that leaves a fraction less than $`e^{-\lambda b\sigma_{\mathfrak q}}`$ of the outstanding excess collision probability. One may restrict the displayed sum to upgrades that fit the remaining budget. A single upgrade with $`b\sigma_{\mathfrak q}\gt B_m-\sum_{\mathfrak p}i_{\mathfrak p}\sigma_{\mathfrak p}`$ already rules out all remaining nonnative agreements by the pointwise norm bound. Initially this test dominates the whole-period condition after (2), since each weight $`w_t`$ is subdivided with the same total weight and individual costs $`j\sigma_{\mathfrak q}\le w_t`$. To establish a fixed positive rate by this test, one needs quantitative information on the individual residue-field sizes and the numbers of local layers available at those sizes. For example, a sufficiently large collection of inexpensive residue fields can already suffice at their first layers.

## A limit on the whole-period cost estimate

Fix $`A`$ and use $`m=\lceil Q/\ln2\rceil`$. For a fixed native source, all sufficiently large orders satisfy $`\ln|N(\Phi_t(\alpha))|\ge H\varphi(t)/2`$ by the global exceptional-order bound. The critical imprimitive orders are also finite at fixed source. Their residue characteristics satisfy $`\ell-1\le d`$ and each maximal-order prime above them contributes at most one critical index. Away from critical orders, the imprimitive log mass at $`t`$ is at most $`d\sum_{\ell\mid t}\ln\ell\le d\ln t`$. Thus, eventually, every retained $`t`$ has $`w_t\ge AHQ/3`$. Since $`W\ll HX^2`$ and $`B_m\ge(m-1)H`$, the sufficient condition $`\sum_t w_te^{-\lambda w_t}\gt B_m`$ forces $`\lambda\ll_{\alpha,A}\ln Q/Q`$. At fixed source this matches the order of the rate from (1)–(2). [Exceptional orders over the full range, (1)](only-unit-circle-conjugates-contribute-a-linear-exceptional-order-count.md)

There is also a bound for moving sources with $`d\le C_0Q`$ and $`0\lt H\le1`$. Dobrowolski's theorem and the positive Mahler-measure gap in bounded degree give $`H\ge Q^{-o(1)}`$. Consequently $`X\le Q^{1+o(1)}`$. Write $`I_t`$ for the imprimitive log mass of $`|N(\Phi_t(\alpha))|`$. With the prime restricting the sum to noncritical orders, we have

```math
        \sum_{X\le t\le 2X}^{\prime} I_t
          \ll d\sqrt X+HX+d\ln(2dX).                                    \tag{7}
```

For $`\ell\le\sqrt X`$, summing the noncritical valuation bound over maximal-order primes costs $`O(d\sqrt X)`$ by Chebyshev's estimate. If $`\ell\gt\sqrt X`$ and $`t=t_0\ell^a`$ is imprimitive, the residue order $`t_0`$ is at most $`2\sqrt X`$. A given prime ideal of ramification index $`e`$ and residue degree $`f`$ contributes at most twice, with log mass at most $`ef\ln\ell`$ each time. The term $`f\ln\ell`$ is charged to $`|N(\Phi_{t_0}(\alpha))|`$, which contains the norm of this prime ideal. Counting once per ideal and using the bounded-period index upper bound $`\sum_{j\le L}\ln|N(\Phi_j(\alpha))|\le d\ln(2L)+(4L^2-1)H/3`$ at $`L=\lfloor2\sqrt X\rfloor`$ costs $`O(d\ln(2X)+HX)`$. [Dobrowolski's lower bound](https://doi.org/10.4064/aa-34-4-391-401). [Bounded-period upper bound](how-much-of-a-binary-word-survives-all-bounded-period-reductions.md#two-degree-uniform-bounds-for-the-joint-index)

The remaining $`(e-1)f\ln\ell`$ sums to at most $`\ln|\mathop{\mathrm{disc}}K|`$ over all prime ideals, where $`K=\mathbb Q(\alpha)`$. Indeed the nilradical of $`O_K/\ell O_K`$ has dimension $`d-\sum_{\mathfrak p\mid\ell}f_{\mathfrak p}=\sum_{\mathfrak p\mid\ell}(e_{\mathfrak p}-1)f_{\mathfrak p}`$. It lies in the radical of the trace pairing, since a product with a nilpotent element acts by a nilpotent multiplication matrix. This rank deficiency modulo $`\ell`$ forces the corresponding power of $`\ell`$ to divide the discriminant. Finally $`\ln|\mathop{\mathrm{disc}}K|\le d\ln d+2(d-1)H`$. Counting both possible appearances of any one ideal now proves (7).

The global exceptional-order bound with tolerance $`1/2`$ has $`O(d)`$ exceptions uniformly: its remaining term $`\sqrt d\,\ln^4(3d)/(\ln\ln(3d))^3`$ is $`O(d)`$. There are $`O(d)`$ critical orders in the dyad as well. Outside these sets, $`w_t\lt AHQ/4`$ at a retained order implies $`I_t\ge AHQ/4`$. Thus (7) bounds the total number of exceptions to $`w_t\ge AHQ/4`$, including both sets, by $`O(d)+Q^{1/2+o(1)}`$. This is $`o(B_m)`$ since $`B_m\ge(m-1)H=Q^{1-o(1)}`$ and $`d\le B_m/\ln m`$.

For any fixed $`\lambda\gt0`$ each exceptional term $`w_te^{-\lambda w_t}`$ is at most $`1/(e\lambda)`$, where $`e=\exp(1)`$ here. All other terms together are at most $`W e^{-\lambda AHQ/4}=o(B_m)`$. Therefore

```math
         \sum_t w_t e^{-\lambda w_t}=o(B_m)
         \qquad(Q\to\infty,\ d\le C_0Q).                               \tag{8}
```

Equation (8) concerns the sufficient weighted-average test in (2). An individual whole-period quotient above the remaining norm budget still gives exact recovery in one step. In particular, for a fixed source at large $`Q`$, a period with $`w_t\gt B_m`$ gives exact recovery even when (8) holds. The finer test (6) depends on the distribution of local factors. Even using the exact conditional mean of $`\ln s`$ in (2), an event of probability $`\exp(-o(m))`$ still has $`s=(1/2+o(1))m`$ with conditional probability $`1-o(1)`$ by the binomial Chernoff bound. The term $`d\ln m`$ retains its leading order there.

## Inexpensive degree-one observations

Set $`m=\lceil Q/\ln2\rceil`$ and keep $`A`$ fixed, $`H\le1`$ and $`d\le C_0Q`$. Put $`B_K=\max(2,\ln(|\mathop{\mathrm{disc}}K|d^d))`$. Given $`0\lt\eta\lt1/2`$, take $`K_0\ge C(B_K+\ln(2Q))/\eta`$ for a sufficiently large absolute $`C`$ and sufficiently large $`Q`$ depending on $`A,C_0`$. In $`[\exp(K_0),2\exp(K_0)]`$ the trivial-extension case of Thorner and Zaman's theorem gives $`\gg\exp(K_0-C'B_K)/(dK_0)`$ distinct rational primes with at least one degree-one reduction. This uses their relative error and the effective lower bound on the main term in the presence of an exceptional zero, then removes prime ideals of higher residue degree. [Degree-one primes in a proportional interval](a-nearby-smaller-eligible-prime-field-for-a-marked-unit.md#counting-degree-one-primes-in-the-interval). [Thorner and Zaman, Theorem 1.1 and (1-4)](https://msp.org/ant/2019/13-5/ant-v13-n5-p02-s.pdf)

Discard primes for which some degree-one reduction has order $`t`$ with $`\varphi(t)\le AQ`$. Such $`t`$ satisfy $`t\le2(AQ)^2`$, and their characteristics divide the nonzero product of $`N(\alpha^t-1)`$ over these indices. Its logarithmic absolute value is $`O_A(HQ^4+dQ^2)`$. Increasing $`C`$ leaves at least $`\exp((1-\eta/3)K_0)/K_0`$ eligible rational primes. Use one degree-one reduction at each.

A natively nonzero signed difference at width $`m`$ vanishes at no more than $`B_m/K_0`$ of these primes. Conditional on an observed but natively false equality as in (2), a uniform choice from the pool preserves the equality with probability at most $`B_m\exp(-(1-\eta/3)K_0)\le\exp(-(1-\eta/2)K_0)`$. Each log cost is at most $`K_0+\ln2`$. Some test of actual cost $`w`$ therefore leaves at most $`\exp(-(1-\eta)w)`$ of the excess collision probability. This also applies after earlier tests. The available orders here can range over several dyads.

When $`B_K=o(Q)`$, one can take fixed $`\eta`$ and $`K_0=o(Q)`$, use degree-one tests within a smaller-ring budget, and refine a primary factor to reach the desired natural width as in (5). A positive rate in this calculation measures the recovery of existing native entropy. In particular, if the original prime already has the native equality partition, the excess collision probability at that prime is zero.
