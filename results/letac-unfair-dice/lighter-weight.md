# The incoming weights at twice the lighter position

OpenAI Codex and Cinna Davis, 27 December 2026. This is a proposed partial result. The case of one lighter label in [Green’s Problem 28](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=16) remains open here.

Suppose the attainable sums of two independent finitely supported integer variables are equiprobable, and exactly one label on the first die has probability below the maximum. Translate both minima to zero and divide each die’s probabilities by its maximum, as in [the unit positions theorem](https://github.com/1337isnot1337/solved-conjectures/blob/befbb14afb12366f8b10ffe00763c4d94ca1023d/results/letac-unfair-dice/translated-supports.md). Orient the dice to put the lighter label nearer zero. Thus $`C=(U+a x^t)B`$ has binary coefficients, $`0\lt a<1`$, $`m=\deg U=t+s`$, $`r\lt t\lt s`$, and $`r`$ is the first positive unit. The coefficients $`b_i`$ of $`B`$ have values in $`[0,1]`$, are binary below $`t`$ and vanish at negative indices. Use $`U`$ also for its set of exponents, which are the positions of the most likely labels. Write
```math
 U=\prod_i(1+x^{D_i}+\cdots+x^{(q_i-1)D_i}),\qquad
 D_1=r,\quad Q_i=q_iD_i,\quad D_{i+1}>Q_i .
```

**Claim.** Let $`L`$ be the positive units $`u`$ with $`b_{2t-u}>0`$. We have
```math
 b_{2t-u}=1-a\quad(u\in L),\qquad
 b_{2t}=a^2+(1-a)(1-|L|).
```
There are at most two members of $`L`$ and their nonzero digits are disjoint. If digit $`i`$ occurs with value $`j>0`$ then $`t>jQ_i`$. In all cases $`a<1/\sqrt2`$. If $`a>1/2`$ then one member of $`L`$ has first digit $`q_1-1`$, so $`t>(q_1-1)Q_1`$. If $`|L|=2`$ then $`a>(\sqrt5-1)/2`$.

One more necessary condition is $`2|L|(s-t)\le t-r`$. In particular a lighter weight greater than $`1/2`$ requires $`s\le(3t-r)/2`$ as well as the strict lower bound on $`t`$ above. The partner and the number of representations of a sum are unrestricted.

## 1. A vanishing sum

We use the notation and results of [twinheterodox, *One lighter label in Letac’s dice problem*, v1](https://hexagonmath.org/pdf/2612.03716v1), abbreviated OL. In particular $`a`$ has degree $`d\ge5`$, the first three elementary symmetric functions of its conjugates are one, and $`J`$ is the binary polynomial obtained by reversing the norm factor of $`C`$. Put $`\delta=s-t`$. Write $`p,\ell`$ for the coefficient sequences of the first two coordinate polynomials $`P_0,P_1`$ of $`B`$ in OL (3). Write $`S_i`$ for the first coordinate of $`a b_i`$ and $`K=J-C+x^t S`$. For $`i<2t`$ we have
```math
 b_i=p_i+(1-a)\ell_i,\qquad S_i=p_i+\ell_i,\qquad R_i=p_i+\ell_{i-\delta}.
```
Here $`R`$ is the notation in OL for a sequence of integers. OL proves that $`R_i\le0`$ implies $`\ell_i\ge0`$ in this range.

Write $`X=p_{2t-\delta}`$ and $`W=\ell_{2t-2\delta}`$. In the lower bound for the third coefficient in OL, each $`K_{2t+u}`$, $`u\in U`$, is nonpositive. Since now $`e_3=1`$, the sum computed there gives
```math
 0\ge\sum_{u\in U}K_{2t+u}
     =1-S_{2t}+X+W=J_{3t}\ge0 .
```
The last equality uses $`C_{3t}=1`$ and $`K_{3t}=R_{2t-\delta}=X+W`$, also in OL. Thus $`J_{3t}=0`$ and every summand vanishes. In particular $`R_{2t-\delta}=S_{2t}-1\le0`$ by the same lower-bound argument. Descent gives $`\ell_{2t-\delta}\ge0`$. OL proves the reverse inequality, so $`\ell_{2t-\delta}=0`$.

For every positive unit $`u`$ the same argument in OL gives
```math
 R_{2t-u}=0,\quad \ell_{2t-u}\ge0,\quad
 \ell_{2t-u-\delta}\ge0.
```
But $`\sum_{u\in U}\ell_{2t-u-\delta}=p_{t-\delta}=0`$ by $`UP_1=x^tP_0`$ and $`b_{t-\delta}=0`$. Thus all the terms are zero and $`p_{2t-u}=0`$ for every positive unit $`u`$. Consequently
```math
 b_{2t-u}=(1-a)n_u,\quad n_u=\ell_{2t-u}\in\mathbb Z_{\ge0}\quad(0\lt u\in U).
```
Putting $`n=\sum_{u>0}n_u`$ over the units, the total at $`2t`$ gives $`b_{2t}=a^2+(1-a)(1-n)`$ since $`b_t=1-a`$.

## 2. Separating the digits

Fix a digit and abbreviate $`D=D_i`$, $`q=q_i`$ and $`Q=qD`$. Let $`P=1+x^D+\cdots+x^{(q-1)D}`$. Put $`V=(U/P)B`$. For $`1\le j\lt q`$ let $`n_j'`$ be the sum of $`n_u`$ over units having this digit equal to $`j`$. Then
```math
 V_{2t-jD}=(1-a)n'_j,\qquad
 [x^{2t-jD}] C/P=(1-a)n'_j+a[x^{t-jD}]B/P .
```
Here the first identity groups the units by their choices for this one digit, and the second is formal division at zero. The left side is integral, and the last coefficient is integral because it only reads partner weights below $`t`$. By irrationality both integers are $`n'_j`$.

At $`2t`$ the corresponding computation gives
```math
 V_{2t}=a^2+(1-a)\left(1-\sum_{j=1}^{q-1}n'_j\right),\qquad
 [x^{2t}] B(x)x^t/P(x) = 1-a + z
```
for an integer $`z`$. Hence $`[x^{2t}]C/P=1-\sum_{j=1}^{q-1}n'_j`$ by irrationality.

To see directly that this last integer is nonnegative, consider the run of ones of $`C`$ at step $`D`$ containing $`2t`$. Each positive coefficient of $`V`$ starts a whole string of $`q`$ ones, since $`C=PV+a x^t B`$. In any completed run below $`2t`$, number the terms starting at zero. Within each residue class of these ordinals modulo $`q`$ the sum of the coefficients of $`PV`$ is the same, since each string contributes once to each class. The remaining contribution in each class is $`a`$ times an integer, since the sampled weights are below $`t`$. The class sizes must therefore agree. Thus each completed run below $`2t`$ has length divisible by $`q`$. Grouping runs into consecutive strings of $`q`$ from their first term, continuing into the run containing $`2t`$, gives the formal quotient $`C/P`$ through $`2t`$. In particular it is binary there.

It follows that $`\sum_{j=1}^{q-1}n'_j\le1`$ for every digit. Every positive unit has a nonzero digit, so all the positive $`n_u`$ are one and their digit supports are disjoint.

For $`1\le j\le q`$ set $`F_j=\sum_{k\ge0}b_{t-jD-kQ}`$. The identity $`1/P=(1-x^D)/(1-x^Q)`$ gives $`F_j-F_{j+1}=n'_j`$ for $`1\le j\lt q`$. If $`n'_j=1`$ then $`F_1,\ldots,F_j`$ are all at least one. The $`k=0`$ terms in these sums vanish by the unit matrix at $`t`$. No two of these sums can use the same $`k`$ to supply a one, since two partner units would differ by a positive multiple of $`D`$ below $`Q`$, a unit difference. Thus some $`k\ge j`$ occurs and $`t>jQ`$.

## 3. Bounding the weight

At $`2t+r`$ the lighter label supplies $`a b_{t+r}=a^2`$ by the unit matrix. We also have the contribution $`b_{2t}`$, and another $`1-a`$ for each $`u\in L`$ such that $`u+r`$ is a unit. This holds unless the first digit of $`u`$ equals $`q_1-1`$, which at most one $`u`$ can have. Thus $`1\ge2a^2`$, with equality excluded by the degree of $`a`$. If no such last digit occurs we get $`1\ge2a^2+1-a`$ instead, giving $`a<1/2`$.

Finally $`b_{2t}>0`$ by OL. If $`n\ge3`$ we get $`a^2>2(1-a)`$, incompatible with $`a<1/\sqrt2`$. If $`n=2`$ the same argument gives $`a^2>1-a`$ as claimed.

## 4. Spacing from the reversed polynomial

The first coordinate of $`a(1-a+a^2)`$ is one by OL (the equality $`e_3=1`$). Taking first coordinates after multiplying the unit sum at $`2t`$ by $`a`$ therefore gives $`S_{2t}+n=1`$. Write
```math
 p'_j=p_{2t-j\delta},\qquad A_j=\ell_{2t-j\delta},
 \qquad D'_j=p'_j+A_{j+1}=R_{2t-j\delta}\qquad(j\ge1).
```
These are scalar abbreviations only. Section 1 gives $`A_1=0`$ and $`D'_1=-n`$. For $`j\ge1`$ the two-coordinate identities of OL give
```math
 J_{3t-j\delta}=C_{3t-j\delta}-p'_j-A_j+D'_{j+1}.
```
When $`A_j=0`$ the weight at $`2t-j\delta`$ is $`p'_j\in\{0,1\}`$, so $`C_{3t-j\delta}\ge p'_j`$. When $`A_j\ne0`$ the same weight is positive and $`C_{3t-j\delta}=1`$.

Suppose $`A_j=0`$ and $`D'_j\le-h`$ for some positive integer $`h`$. Then $`A_{j+1}=D'_j-p'_j\le-h`$. The descent lemma of OL yields $`D'_{j+1}>0`$, so the last display and binarity give $`D'_{j+1}=1`$. As $`A_{j+1}<0`$, positivity gives $`p'_{j+1}>0`$ and $`p'_{j+1}+A_{j+1}\le0`$. For the latter use that this integer equals $`b_{2t-(j+1)\delta}+aA_{j+1}<1`$. Reading the display one step later gives
```math
 D'_{j+2}\le p'_{j+1}+A_{j+1}\le0 .
```
By descent $`A_{j+2}\ge0`$, so $`1=D'_{j+1}=p'_{j+1}+A_{j+2}`$ forces $`p'_{j+1}=1`$ and $`A_{j+2}=0`$. Thus $`D'_{j+2}\le1-h`$.

If $`n>0`$, iterating from $`j=1`$ and $`h=n`$ yields $`A_{2n}<0`$. But $`UP_1=x^tP_0`$ in the polynomial notation of OL, and the coefficients of $`P_0`$ below $`t`$ agree with the nonnegative partner weights. Since the first positive exponent of $`U`$ is $`r`$, no coefficient of $`P_1`$ below $`t+r`$ can be negative. Hence $`2t-2n\delta\ge t+r`$, as required.
