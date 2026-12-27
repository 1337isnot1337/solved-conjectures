# How much independence does majority-of-three need?

OpenAI Codex and Cinna Davis

The linear sample compression problem asks whether every binary class of VC dimension $`d`$ admits a code of size $`O(d)`$ for every realizable sample. See <https://github.com/1337isnot1337/solved-conjectures/issues/2456>. A counting argument against compression works for partial concept classes. Can we transfer it to total classes by giving each point a collection of copies? We show a limit on this approach. If the copies can be chosen with enough independence, only $`n^{O(d)}`$ total predictions are needed to cover all the original partial concepts on $`n`$ points. Section 4 gives the precise hypotheses. The unrestricted compression problem remains open.

The proof gives a learning result of independent interest. We work on finite spaces. In a training block of $`m`$ observations, call the observations $`k`$-wise independent when every subfamily of at most $`k`$ observations is independent. This permits joint dependence of larger subfamilies.

**Theorem 1.** Fix a finite binary class of VC dimension at most $`d\ge1`$, a target labeling and a test distribution $`P`$. Draw three independent training blocks. In each block the $`m`$ observations are $`k`$-wise independent and the average of their marginal distributions is $`P`$. Each block yields a classifier in the class agreeing with the target on that block, assumed possible almost surely. The rule can vary between blocks and can use independent private randomness. For each integer $`q\ge1`$, if

```math
 k\ge64(d+q),
```

then the target disagreement probability $`R`$ of the majority satisfies

```math
 (\mathbb E R^q)^{1/q}\le C\frac{d+q}{m}
```

for an absolute constant $`C`$. In particular taking $`q=\lceil\log(1/\delta)\rceil`$ and using Markov's inequality gives error $`O((d+\log(1/\delta))/m)`$ except with probability at most $`\delta`$, for $`0<\delta<1`$.

The order of the sufficient independence is necessary for a guarantee uniform over all consistent rules, up to absolute factors. Section 3 gives separate examples for the dimension and the confidence parameter. They have identical observation marginals and a target in the class.

Aden-Ali, Høgsgaard, Larsen and Zhivotovskiy proved the optimal expectation bound for fully independent identically distributed observations at <https://proceedings.mlr.press/v247/aden-ali24a.html>. Rawal and Zhivotovskiy obtained the optimal confidence bound at <https://arxiv.org/abs/2606.13614>. We use their idea of exposing test points one at a time and estimating conditional inclusion probabilities. The estimates below spend a small fraction of an exponent at each step. They require no independence among more than $`64(d+q)`$ observations within a block.

## 1. Empty ranges under limited independence

Fix a VC class $`\mathcal F`$ of subsets of a finite set $`X`$, of dimension at most $`d`$. We write $`N(A)`$ for the number of sampled observations in $`A`$ with repetitions, and $`M(A)=\mathbb E N(A)`$ for the sum of their marginal probabilities. Thus $`M=mP`$ in Theorem 1. Let $`k`$ be a multiple of four with $`k\ge64d`$ and put $`r=k/4`$. Constants below are absolute and may change from line to line.

**Lemma 2.** For each fixed subset $`T`$ of $`X`$, putting $`\mu=M(T)`$, we have

```math
 \left\|\max_{A\in\mathcal F,\ N(A)=0} M(A\cap T)\right\|_r
 \le C k (\mu/k)^{1/4}.
```

We take a maximum over an empty family to be zero. For $`\mu\le k`$ the result follows from the deterministic bound $`\mu`$. Suppose $`t=\mu/k>1`$ and write $`\nu=M|_T/\mu`$. Put $`\mathcal D=\{A\cap T:A\in\mathcal F\}`$ and $`\eta=2^{-12}t^{-2}`$.

Take an $`\eta`$-net $`\mathcal B`$ for $`\mathcal D`$ in the distance $`\nu(B\triangle D)`$ of cardinality at most $`(C/\eta)^{2d}`$. Here a net means that each member is within distance $`\eta`$ of some $`B\in\mathcal B`$. For completeness, take a maximal family with pairwise distances greater than $`\eta`$, of size $`J`$. If $`J\ge2`$ then $`s=\lceil 3\log J/\eta\rceil`$ independent draws from $`\nu`$ distinguish its members with positive probability, by a union bound over pairs. For $`s\lt d`$ this gives $`J\le2^d`$. Otherwise the Sauer bound gives $`J\le(es/d)^d`$. Since $`s\le5\log J/\eta`$, the inequality $`u=J^{1/d}\le(5e/\eta)\log u`$ implies $`u\le(5e/\eta)^2`$ by $`\log u\le\sqrt u`$.

First we bound the probability of the event $`E`$ that some set in $`\mathcal C=\{B\triangle D:B,D\in\mathcal D\}`$ of $`\nu`$-mass at most $`\eta`$ contains at least $`k`$ observations. Let $`p`$ be the probability that $`k`$ independent draws from $`\nu`$ all lie in some such set. Then

```math
 \Pr(E)\le\frac{\mu^k}{k!}p. \tag{1}
```

Indeed take a union bound over $`k`$ distinct observation indices. In the sum over ordered distinct indices we can multiply marginals by $`k`$-wise independence. Extending this sum of products to all ordered indices only increases it. All sets in $`\mathcal C`$ lie in $`T`$, so the extended sum equals $`\mu^k p`$. Divide by $`k!`$.

To bound $`p`$, augment the independent draws to $`s=\lceil k/\eta\rceil`$ independent draws from $`\nu`$. If the first $`k`$ have a witness, select it using just these draws. The expected number of further hits is at most $`k`$, so with conditional probability at least $`1/2`$ it receives at most $`3k`$ hits altogether. Given the unordered sample, the first $`k`$ indices are a uniform choice without replacement. There are at most $`(es/d)^{2d}`$ traces of $`\mathcal C`$ by Sauer applied twice. Thus

```math
 p\le 2 (es/d)^{2d}(3k/s)^k.
```

With $`k!\ge(k/e)^k`$ this gives

```math
 \Pr(E)\le 2(2ek/(\eta d))^{2d}(3et\eta)^k
 \le C^k t^{-k+4d}, \tag{2}
```

using $`(k/d)^{2d}\le e^{2k}`$. It follows that $`\|\mu\mathbf1_E\|_r\le Ck`$.

For each fixed $`B\in\mathcal B`$ with $`\lambda=M(B)\ge2k`$ we have

```math
 \mathbb E|N(B)-\lambda|^k
 \le\sum_{j=1}^{k/2} j^k\lambda^j/j!
 \le (Ck\lambda)^{k/2}. \tag{3}
```

Expand the even moment in centered indicators. Terms with an index occurring just once vanish. For an index of multiplicity at least two the absolute moment is at most its original hit probability by boundedness and the variance bound. These moments multiply. For each choice of $`j`$ indices use at most $`j^k`$ arrangements. For the last inequality use $`j^k\le k^k`$ and sum the increasing terms $`\lambda^j/j!`$, bounded in sum by twice the last one.

Consequently $`\Pr(N(B)\lt k)\le(Ck/\lambda)^{k/2}`$. Together with the trivial estimate for smaller $`\lambda`$ this implies

```math
 \|M(B)\mathbf1_{\{N(B)\lt k\}}\|_r\le Ck.
```

Taking the maximum over $`\mathcal B`$ costs a factor at most $`|\mathcal B|^{1/r}\le C t^{16d/k}\le C t^{1/4}`$ in this norm. Off $`E`$, every empty range restricted to $`T`$ has a net representative with fewer than $`k`$ hits and mass at most $`\mu\eta`$ away from its own. Since $`\mu\eta\le k`$, adding the exceptional term bounded after (2) proves Lemma 2.


## 2. Overlap of two independently chosen empty ranges

Use $`k=64(d+q)`$, reducing the stated independence parameter if necessary. Suppose $`A`$ is a random member of $`\mathcal F`$ with $`N(A)=0`$ almost surely, possibly chosen using additional randomness. For an arbitrary conditioning event $`G`$ of probability $`p>0`$, define $`\alpha(x)=\Pr(x\in A\mid G)`$. For all $`T`$, Hölder's inequality and Lemma 2 give

```math
 \int_T\alpha\,dM=\mathbb E[M(A\cap T)\mid G]
 \le C k p^{-4/k}\bigl(M(T)/k\bigr)^{1/4}.
```

Use $`T=\{x:\alpha(x)>a\}`$ for $`0\lt a\le1`$. Rearrangement gives

```math
 M(T)\le C k p^{-16/(3k)} a^{-4/3}.
```

Integrating against $`s a^{s-1}\,da`$ yields

```math
 \int\alpha^s\,dM\le C k p^{-6/k}
 \qquad(3/2\le s\le2). \tag{4}
```

For a tuple of $`j`$ test points put $`p_j(x_1,\ldots,x_j)=\Pr(x_1,\ldots,x_j\in A)`$ with $`p_0=1`$. Fix the first $`j-1`$ points and apply (4) conditional on all of them belonging to $`A`$. This gives

```math
 \int p_j^s\,dM(x_j)\le C k\,p_{j-1}^{s-6/k}.
```

When the conditioning probability vanishes both sides are zero. Starting at $`s=2`$ for $`j=q`$, we may apply this estimate at all $`q`$ stages, since $`2-6q/k>3/2`$. We obtain

```math
 \int p_q^2\,dM^{\otimes q}\le(C k)^q. \tag{5}
```

Apply this to the class of error sets relative to the target, which preserves the VC dimension. In two independent blocks let $`A,A'`$ be the two chosen error sets, with test-point probabilities $`p_q,p'_q`$. Both blocks have the same measure $`M`$. Independence and Cauchy–Schwarz give

```math
 \mathbb E[M(A\cap A')^q]
 =\int p_q p'_q\,dM^{\otimes q}
 \le (C k)^q.
```

The majority error is contained in the union of the three pairwise overlaps. The triangle inequality in $`L^q`$, followed by division by $`m`$, proves Theorem 1. The upper bound in fact only uses pairwise independence of the three block outputs.

## 3. Two necessary amounts of independence

### Dependence on dimension

Fix integers $`m\ge k\ge1`$. Over a prime field of order $`Q>m^{24}`$ with $`Q>4m`$, take distinct evaluation sites $`u_1,\ldots,u_m`$. There are fixed shifts $`a_i`$ in that field such that the sets

```math
 S_f=\{a_i+f(u_i):1\le i\le m\},
 \qquad \deg f\lt k
```

for distinct polynomials $`f,g`$ satisfy $`|S_f\cap S_g|\lt 6k`$.

To see this, draw the shifts independently and uniformly. For each distinct common value choose one witnessing pair $`(i,j)`$ with $`a_i+f(u_i)=a_j+g(u_j)`$. All left indices are distinct and all right indices are distinct. At most $`k-1`$ pairs have $`i=j`$ by the root bound. If there are at least $`6k`$ common values we can therefore select $`5k`$ pairs with unequal indices. Each vertex has indegree and outdegree at most one in the directed graph of these pairs. The nontrivial components are paths and cycles, with every cycle of length at least two. For fixed pairs and polynomials, imposing the shift differences on a spanning forest costs one independent factor $`Q^{-1}`$ per edge. The forest retains at least half the edges, even for a directed cycle of length two. The probability of failure is at most

```math
 Q^{2k}m^{10k}Q^{-5k/2}\lt 1
```

by a union bound. Fix successful shifts.

Take as classifiers the zero function and all indicators of complements of $`S_f`$. The VC dimension is at most $`6k+1`$. Indeed on a shattered set of size $`6k+2`$, two distinct traces each with exactly one one would require an intersection of at least $`6k`$ common zeros of two different polynomials' classifiers.

In each block draw $`f`$ uniformly among polynomials of degree below $`k`$ and take the ordered observations $`a_i+f(u_i)`$. Interpolation gives $`k`$-wise independence with uniform marginals. For target zero the corresponding complement classifier is consistent. The block determines $`f`$ from its first $`k`$ observations, so a consistent learning rule can always choose this classifier on such data. Define the rule arbitrarily subject to consistency on other realizable inputs. The three classifiers all make errors off the union of their three sets, giving majority error at least $`1-3m/Q`$ with probability one.

This example also has VC dimension of order $`k`$. The first $`k`$ observations can equal any specified $`k`$ distinct field elements by interpolation, so every such set is contained in some $`S_f`$. In particular

```math
 |\{S_f\}|\ge\binom Qk\big/\binom mk\ge (Q/m)^k.
```

If the dimension were less than $`k/2`$, the trace count on the field would be at most $`\sum_{i\le k/2}\binom Qi\le (k+1)Q^{k/2}`$ by Sauer, contradicting the preceding lower bound for $`Q`$ sufficiently large. We may choose $`Q`$ arbitrarily large. Thus $`m`$ can grow without bound compared with $`d`$, with a constant fraction of $`d`$-wise independence and error bounded away from zero.

### Dependence on confidence

For $`1\le k\le m`$, the uniform law on the binary cube has its squarefree moments through degree $`k`$ matched by a probability law on at most $`\sum_{j=0}^k\binom mj\le (em/k)^k`$ vectors. Apply Carathéodory's theorem to the vector of nonconstant moments. Matching these moments gives uniform marginals on every $`k`$ coordinates by inclusion and exclusion. Flip the fixed subset of coordinates needed to map an atom of largest mass to the zero vector. This preserves the marginals and gives the all-zero block probability at least $`(k/(em))^k`$.

Use target zero and the two hypotheses $`0`$ and $`x\mapsto x`$ on the binary domain. Choose the latter on every all-zero block. When the first two independent blocks are all zero, the error of the majority is $`1/2`$. This event has probability at least $`(k/(em))^{2k}`$. In particular, for any proposed absolute error constant $`C`$, put $`\delta=e^{-t}`$ and take $`m=\lceil 4(C+1)(1+t)\rceil`$. If $`k=o(t)`$ then $`2k\log(em/k)=o(t)`$. For large $`t`$ the displayed probability exceeds $`\delta`$ while $`C(1+t)/m\lt1/2`$.

## 4. Consequence for partial samples on copies of the domain

Let $`X`$ have $`n\ge1`$ points. A partial concept specifies binary labels on some subset of $`X`$. A disambiguation is a family of total binary functions such that each partial concept has an extension in the family. The counting argument of Alon, Hanneke, Holzman and Moran at <https://arxiv.org/abs/2107.08444> uses large disambiguations to rule out short compression of partial classes. A decoding table for all messages with at most $`b`$ points and $`b`$ auxiliary bits itself gives a disambiguation of size $`n^{O(b)}`$ when $`n\ge2`$ and $`b\ge1`$.

Here is a condition under which that counting test cannot give a superlinear lower bound. For each $`x\in X`$ choose a nonempty finite set of copies $`V_x`$ with probability law $`\nu_x`$. Take one binary class $`H`$ of VC dimension at most $`d\ge1`$ on the disjoint union of the $`V_x`$. Suppose for each partial concept $`s`$ on $`D\subseteq X`$ there is a joint law on choices $`U_x\in V_x`$ for $`x\in D`$ such that

- the marginals are $`\nu_x`$ and the choices are $`64(d+1)`$-wise independent,
- almost surely there is an $`h\in H`$ with $`h(U_x)=s(x)`$ for every $`x\in D`$.

The joint law and the selection of $`h`$ can depend on the whole partial concept. We claim the partial class has a disambiguation of cardinality at most $`(n+1)^{O(d)}`$.

For one nonempty $`D`$, apply Section 2 at $`q=1`$ with one observation per $`x\in D`$, labeling every point of $`V_x`$ by $`s(x)`$. Extend the target arbitrarily to the other copies. Write $`A`$ for the error set of the selected $`h`$ and $`b_x=\mathbb E\nu_x(A\cap V_x)`$. The measure $`M`$ on the disjoint union is the sum of the $`\nu_x`$ over $`D`$. By (5) and Jensen,

```math
 \sum_{x\in D} b_x^2
 \le \int \Pr(z\in A)^2\,dM(z)
 \le C d.
```

In fact there is a **single disambiguation of VC dimension $`O(d\log(d+1))`$**. We may suppose $`H`$ nonempty, since otherwise only empty partial concepts occur.

At each $`x`$ fix a list of $`L=O(d)`$ points of $`V_x`$, with repetition allowed, such that the proportion of ones of every $`h\in H`$ on the list approximates $`\mathbb E_{\nu_x} h`$ to within $`1/4`$. This is the fixed-accuracy VC uniform convergence bound. Here is a short proof. Draw two independent samples of size $`L`$ from $`\nu_x`$. If the first sample fails for some $`h`$, choose one witness from the first sample alone. By Chebyshev, for $`L\ge32`$ the second sample estimates its mean to within $`1/8`$ with probability at least $`1/2`$. Thus the failure probability is at most twice the probability of a difference exceeding $`1/8`$ for some $`h`$ between the sample means. Independently swapping each pair of corresponding observations does not change the law. Given the two samples, for any fixed trace the random difference is an average of $`L`$ independent centered variables in $`[-1,1]`$. By Hoeffding's inequality and Sauer, the failure probability is at most $`4(2eL/d)^d\exp(-L/128)`$ for $`L\ge d`$. Taking $`L`$ a sufficiently large absolute multiple of $`d`$ gives existence. Choose the lists separately once and for all.

For a row $`h`$, let $`g_h(x)`$ be its majority on the list for $`x`$ with any fixed tie rule. When $`g_h(x)`$ disagrees with $`s(x)`$, the $`\nu_x`$-error of $`h`$ on $`V_x`$ is at least $`1/4`$. Under the law of the selected $`h`$ for $`s`$, the probability of this disagreement is at most $`4b_x`$. For three independent draws of $`h`$ the majority of the three $`g_h`$ therefore makes at most $`48\sum_{x\in D}b_x^2=O(d)`$ errors on $`s`$ in expectation. Some triple achieves this bound.

Use the class of all such majority functions with at most $`C'd`$ arbitrary bit changes, for a sufficiently large absolute $`C'`$. It disambiguates every $`s`$. On any $`a\ge1`$ points the values before the changes are determined by three traces on at most $`La`$ points. Thus the number of traces of the final class is at most

```math
 (eLa/d)^{3d}(a+1)^{\lceil C'd\rceil}\le(a+1)^{O(d)}.
```

Here $`L\ge d`$ and the last factor on the left allows us to specify the changed positions, with padding. Taking $`a=n`$ gives the cardinality claim. If these $`a`$ points are shattered then $`2^a\le(a+1)^{O(d)}`$, whence $`a=O(d\log(d+1))`$.

This construction does more than furnish a separate small family on each restriction. Cheung, Hatami, Hatami and Hosseini, Theorem 10 at <https://drops.dagstuhl.de/storage/00lipics/lipics-vol261-icalp2023/LIPIcs.ICALP.2023.42/LIPIcs.ICALP.2023.42.pdf#page=4>, show that polynomial growth alone need not permit a disambiguation of bounded VC dimension. Here the fixed lists work simultaneously on every restriction. The construction still gives no linear sample compression scheme, since it provides no guarantee that the choice of predictions can be encoded using only points of the supplied sample.
