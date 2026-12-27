# A sharp transversal bound from a core of size 3t

OpenAI Codex and Cinna Davis · 27 December 2026

For [Erdős 616](https://www.erdosproblems.com/616), call an $`r`$-uniform family local if each nonempty subfamily with union of size at most $`3r-3`$ has a common point. Write $`\tau`$ for the least size of a set meeting every edge.

**Theorem.** For all sufficiently large integers $`t`$, suppose a local family of rank $`r\ge3`$ has $`\tau\gt t`$. If there is a set $`K`$ of $`3t`$ points such that every edge contains at least $`2t`$ of them, then
```math
 3r\ge16t .
```

The construction on $`3t+1`$ points with private extensions attains this threshold. Removing one core point gives the hypothesis above. [López's criterion](https://github.com/Javilop/erdos-616-local-transversals) uses $`3h-|K|\ge3t+2`$, with $`h`$ the minimum number of hits. Here the guaranteed value is $`3t`$. We do not assume any bound on the number of edges with just $`2t`$ hits. The existence of a suitable core is an extra hypothesis. The unrestricted sharp bound remains open.

The proof works by contradiction along a sequence with $`t\to\infty`$. For each $`t`$-set in the core, choose an edge missing it. Record its points outside the core as labels. Each partition into three $`t`$-sets must have a common label. We prove that one label works for **all** choices of edges, including alternatives to those initially selected. This point enlarges the core to $`3t+1`$.

## 1. The excess available outside the core

Suppose
```math
 f=\lfloor(t-1)/3\rfloor,\qquad r\le 5t+f,\qquad
 L=r+2\le 5t+f+2 .
```
All pairs meet. A triple with no common point would have three disjoint nonempty pair intersections, so its union would have size at most $`3r-3`$. Thus triples meet. For four edges with empty common intersection their **excess**, the total of their sizes minus the size of their union, is at most $`L`$.

We use the minimum pair argument from [the all-rank bound, Section 1](https://github.com/1337isnot1337/solved-conjectures/blob/9625b00a94a239ad26dfa498bd3b38e9f31e038f/research/erdos-hajnal-tuza-local-transversals/AVOIDANCE.md) and the following deletion calculation. In the subfamily avoiding $`W`$, put $`q=|W|`$, $`n=t-q`$ and let $`M`$ be the least pair intersection. Any $`n`$ points are avoidable in this subfamily, so $`M\ge n+1`$. Initially $`M\le 2t`$. Indeed the cited argument only uses $`2r\le11t+1`$ to obtain this fact.

Whenever $`M\le2n`$, take a minimizing pair and adjoin two edges avoiding two $`n`$-subsets that together cover its intersection. Each added edge meets the pair's union in at least $`M+n`$ points. Consequently
```math
 3M+2n\le L. \tag{1}
```
Here and below counting excess still works for repeated edges, since the union and the common intersection ignore repetitions.

For any three edges $`A,B,C`$ in this subfamily with at most $`n`$ common points, choose a fourth missing an $`n`$-subset of $`B\cap C`$ containing that triple intersection. Counting first $`B,C`$, then the fourth and finally $`A`$ gives
```math
 |A\cap(B\cup C)|\le L-2M-n .
```
For one more forbidden point $`w`$ put $`D=L-2M-2n+1`$. If $`M,D\le2n-1`$, then after the deletion the minimum is at most $`D`$. To see this, take a minimizing pair $`A,B`$ and choose $`E`$ missing $`w`$ and $`n-1`$ points of $`A\cap B`$. The common intersection has size at most $`n`$. The last display at $`A`$ gives $`|A\cap E|\le D`$ after subtracting the $`n-1`$ misses. Choose $`F`$ missing $`w`$ and $`n-1`$ points of $`A\cap E`$. The same argument at $`E`$ gives $`|E\cap F|\le D`$.

Apply this inside a core of size $`3t+a`$ hit at least $`2t+a`$ times in each edge, for $`a=0,1`$. For $`W`$ inside it,
```math
 M\ge t+q+a,\qquad D\le t+f+3-2a .
```
Starting from $`q=0`$, we obtain $`M\le2n`$ for every $`q\le f-1+a`$. Indeed at each preceding step $`q\le f-2+a`$, (1) gives $`M\le2n-1`$ since $`8n\gt L`$, and $`D\le2(n-1)`$ since $`t\ge3f+1`$. At $`a=1,q=f`$, (1) contradicts $`L\le5t+f+2`$. At $`a=0,q=f-1`$ we get
```math
 t+q\le M\le t+q+1. \tag{2}
```

Return to $`K`$ of size $`3t`$. Each $`t`$-subset $`S`$ of $`K`$ can be missed. Any edge doing so has trace exactly $`K\setminus S`$. Call $`S`$ its hole and write $`P_S`$ for the set of its labels. Choose one such edge for every hole, arbitrarily. In particular $`|P_S|\le4t`$. Every partition of $`K`$ into three holes has intersecting label sets, by the triple property.

For $`q=f-1`$ or $`f`$, fix $`W\subset K`$ of size $`q`$ and write
```math
 k=t-q,\qquad u=t-3q,\qquad |K\setminus W|=4k-u.
```
Three holes forming a sunflower with core $`W`$ consist of $`W`$ and three disjoint $`k`$-sets, called petals. The corresponding edges have $`k-u`$ common core points. If they have at most $`u`$ common labels, a fourth edge can miss all their common points and $`W`$. For any such completion, the excess on $`K`$ alone is at least $`8t-(3t-q)=5t+q`$. This gives the rule
```math
 \text{excess on labels}\ +\ (|K\cap E_4|-2t)\ \le\ f+2-q . \tag{3}
```
The excess of the first three label sets is at most the excess of all four.

**Pair rule.** Two chosen edges whose holes meet in $`f-1`$ points have at most three common labels.

For this proof $`q=f-1`$, so $`4\le u\le6`$. With $`W`$ fixed, suppose two disjoint petals give edges with more than three labels in common. For every third petal disjoint from both, all three edges have more than $`u`$ common labels by (3). Thus the other two pairs also have more than three. This propagates to every disjoint pair of petals. Indeed with one petal fixed we can change the other one point at a time. A spare petal disjoint from the fixed, old and new petals exists since $`4k-u\ge3k+1`$. Apply the implication twice. Any two petals also have a common disjoint petal.

But by (2) a minimizing pair among all edges missing $`W`$ has at least one edge $`A`$ hitting the core exactly $`2t`$ times. The pair has at most one common label. Choose a petal of size $`k`$ inside their common core points and use its chosen edge as the third. This triple has at most $`t+q+1-k= k-u+1`$ common core points and at most one common label. Complete it by avoiding those points and $`W`$. As in (3) the label excess is at most three. The hole of $`A`$ and the third hole have disjoint petals. Even if $`A`$ was not the initially chosen edge of its hole, the propagation would force more than three shared labels for this pair as well. Indeed two chosen petals disjoint from each other and from the hole of $`A`$ can be used with $`A`$, with the third petal fixed as one of the two. This is a contradiction.

**Consequence.** There is no sunflower of three holes with core size $`f-1`$ on which the three edges all carry the same two distinct labels. The pair rule allows at most three common labels, so (3) applies. Two labels each used three times already cost four.

## 2. A sunflower of prescribed core size

We will need the following elementary density version. All densities on a layer mean proportions of subsets of the prescribed size.

**Lemma.** Any family of $`t`$-sets on $`3t`$ points with density bounded below by a positive constant contains, for all sufficiently large $`t`$, three sets forming a sunflower of core size $`f-1`$.

We give the proof because only knowing that some sunflower exists would lose the constant in (3).

### A matching in a family with nearly constant conditional densities

For fixed $`c\gt0`$ there are constants $`J`$ and $`\epsilon\gt0`$ with the following property as $`s/N\to1/4`$. Take a family on the $`s`$-layer of $`N`$ points of density at least $`c`$. Suppose prescribing the presence of any at most $`J`$ points changes its density by at most $`\epsilon`$. Then the family contains three disjoint sets.

For a proof, let $`H`$ be its upward closure. At some $`p\in[0.27,0.31]`$ the total influence of $`1_H`$ under the independent $`p`$-biased measure is at most 25. Indeed the derivative of the probability of this increasing event equals the sum of the probabilities of being pivotal, by differentiation. If no three disjoint members exist, this probability of $`H`$ is at most $`2/3`$ at each such $`p`$. Assign each point to one of three bins with probabilities $`p,p,p`$, leaving it unused otherwise. Each bin has that biased law and at least one must fail.

By [Friedgut's junta theorem](https://arxiv.org/pdf/1703.10116#page=2), $`1_H`$ agrees to within probability $`c/20`$ with a Boolean function depending on $`J=J(c)`$ coordinates. Here is a verification for this range of biases. Expand in products of the independent centered unit-variance bits $`z_i`$, which satisfy $`|z_i|\le2`$. The operator multiplying coefficients of degree $`j`$ by $`10^{-j}`$ contracts $`L^2`$ to $`L^4`$. In one coordinate,
```math
 \mathbb E(a+bz_i/10)^4\le(a^2+b^2)^2
```
by expansion. Iterate the one-coordinate bound and the triangle inequality in $`L^2`$ for the sum of the two squares. By duality the operator contracts $`L^{4/3}`$ to $`L^2`$. For the expansion $`1_H=\sum_S b_S z_S`$ with $`z_S=\prod_{i\in S}z_i`$, the coefficient of $`z_i`$ as a function of the other bits is the difference between the two restrictions times $`\sqrt{p(1-p)}`$. Write $`I_i`$ for the pivotal probability. Hence
```math
 \sum_S |S| b_S^2\le25,\qquad
 \sum_{S\ni i,\ |S|\le d} b_S^2\le10^{2d} I_i^{3/2}.
```
The squared error from dropping degrees above $`d`$ is at most $`25/d`$. Below this cutoff, dropping terms involving any $`i`$ with $`I_i\lt\lambda`$ costs at most $`25\cdot10^{2d}\sqrt\lambda`$. Take $`d`$ large, then $`\lambda`$ small and round at $`1/2`$. At most $`25/\lambda`$ coordinates remain.

Draw the biased set $`Y`$, conditioning on $`|Y|\ge s`$, an event of probability $`1-o(1)`$. Choose a uniform $`s`$-subset $`X`$ inside $`Y`$. Its law is uniform on the layer. Given $`X`$, the probability that the approximating function fails on $`Y`$ depends only on the pattern of $`X`$ on its $`J`$ coordinates. For every such pattern the conditional density of our family differs from its density by $`O_J(\epsilon)`$, by inclusion-exclusion and the positive lower bound on each pattern probability. Thus with probability at least $`(c-O_J(\epsilon))(1/3-c/20-o(1))`$, $`X`$ belongs to the family and the approximating function fails. But then $`Y\in H`$. For small $`\epsilon`$ this exceeds the approximation error even after the conditioning. This proves the matching assertion.

### Adjusting the number of prescribed points

For a bounded function $`g`$ with $`|g|\le1`$ on a layer with $`s/N`$ bounded away from zero and one, let $`g_A`$ be its mean conditional on including $`A`$. Write
```math
 d_A=\sum_{B\subseteq A}(-1)^{|A|-|B|}g_B .
```
For each fixed $`a`$ we have
```math
 \sum_{|A|=a} d_A^2=O_a(1). \tag{4}
```
To see this, put $`p_j=(s)_j/(N)_j`$, using falling factorials. Then $`d_A`$ is the inner product of $`g`$ with
```math
 h_A(X)=\sum_{B\subseteq A}(-1)^{a-|B|}
                  \mathbf1_{B\subseteq X}/p_{|B|}.
```
The Gram matrix of these functions has bounded absolute row sums. For $`|A\cap A'|=l`$, fix $`C\subseteq A'`$ and $`B_0\subseteq A\cap A'`$ in the two sums. Sum over $`B=B_0\cup D`$, $`D\subseteq A\setminus A'`$. Up to sign and the bounded factor $`1/p_{|C|}`$, the result is a difference of order $`a-l`$ of
```math
 x\longmapsto p_{x+|B_0\cup C|}/p_{x+|B_0|}
      =\prod_{j=|B_0|}^{|B_0\cup C|-1}\frac{s-x-j}{N-x-j}.
```
The rational expression has derivative of order $`a-l`$ bounded by $`O_a(N^{-(a-l)})`$ on $`[0,a]`$, by rescaling $`x`$ by $`N`$. There are $`O_a(N^{a-l})`$ choices of $`A'`$ at that overlap. The row bound follows, so the squared operator norm of taking the inner products is bounded. This proves (4).

As a consequence, if $`R`$ is a uniformly random set of bounded size, with probability tending to one
```math
 g_{R\cup A}=g_A+o(1)
 \quad\text{simultaneously for all } |A|\le J,\ A\cap R=\varnothing. \tag{5}
```
Indeed by (4) the expected sum of $`d_B^2`$ over sets of sizes at most $`J+|R|`$ meeting $`R`$ is $`O(1/N)`$. Now use $`g_A=\sum_{B\subseteq A}d_B`$.

To prove the lemma, start with density at least $`c`$. Choose the constants in the matching assertion. Preassign $`f-1-H_0`$ included points without lowering the density, by averaging, with $`H_0`$ a sufficiently large constant. Restrict to the remaining coordinates and their new layer, where the ratio of sizes tends to $`1/4`$. If prescribing the presence of some at most $`J`$ points changes the density by more than $`\epsilon/2`$, fix their pattern so that the density increases by a constant bounded below in terms of $`J,\epsilon`$. This is possible even for a decrease upon inclusion, since the all-present probability is bounded below and we may prescribe absences too. Each step fixes at most $`J`$ coordinates. The number of steps is bounded by the reciprocal of the guaranteed increase, so $`H_0`$ may be chosen to accommodate them all. For example the all-present probability is at least $`(1/5)^J`$ at every one of this bounded number of steps for sufficiently large $`t`$.

At termination use (5) on the restricted family to include enough further points to bring the total number included to exactly $`f-1`$. The density is at least $`c-o(1)`$ and the conditioning errors are at most $`\epsilon/2+o(1)`$. Use the matching constants for $`c/2`$ from the start. Three disjoint sets in the last layer now give the required sunflower.

## 3. One label on almost all holes

We use [Frankl and Rödl's supersaturation theorem as stated by Keevash and Long, Theorem 1.1](https://people.maths.ox.ac.uk/keevash/papers/fvvi.pdf#page=1). On either the $`t`$-layer of $`3t`$ points or that of $`2t`$ points, a family with no two members meeting in $`f-1`$ points has density at most $`e^{-\kappa t}`$ for an absolute $`\kappa\gt0`$. A family of density at least $`1/(10t)`$ in the second layer contains at least an $`e^{-o(t)}`$ fraction of the ordered pairs meeting in $`f-1`$ points. For the latter statement take any fixed sufficiently small positive exponent in the theorem and then let it tend to zero. The prescribed overlap is a linear distance from both endpoints.

In either layer, or on any fixed $`2t`$ points of the core, write $`p_i`$ for the proportion of holes carrying label $`i`$. Then $`\sum_i p_i\le4t`$. Call a label frequent on this layer if $`p_i\ge e^{-\xi t}`$, for some sufficiently small absolute $`\xi\gt0`$. There are at most $`4t e^{\xi t}`$ such labels. By the pair rule the holes carrying four given labels have no pair at overlap $`f-1`$. Taking $`4\xi\lt\kappa/2`$ gives
```math
 \Pr(\text{at least four frequent labels})\le e^{-\kappa t/3},
 \qquad \sum_{\text{frequent }i}p_i\le3+o(1). \tag{6}
```
All estimates are uniform over the choice of representatives of the holes. In the full layer of $`K`$, the consequence of the pair rule and Section 2 also give
```math
 \max_{i\ne j}\Pr(i,j\in P_S)=o(1). \tag{7}
```

We need one estimate for a uniform ordered pair of disjoint $`t`$-sets $`S,T`$ in $`K`$. If a family $`\mathcal A`$ has density $`p`$, then
```math
 \Pr(S,T\in\mathcal A)\le C p^{1+\gamma} \tag{8}
```
for absolute $`C,\gamma\gt0`$. Here are details giving constants independent of the layer size.

Randomly group the $`3t`$ points into triples. Choose a different ordered pair in each triple, independently and uniformly, giving $`S,T`$ by their respective coordinates. For a fixed grouping let $`Z`$ denote the density of $`\mathcal A`$ among sets choosing one point per triple. The conditional pair probability is at most $`Z^{4/3}`$. Indeed on three symbols the operator averaging over the other two contracts normalized $`L^{3/2}`$ to $`L^3`$. For three nonnegative values the cubed inequality after clearing denominators is the sum, over unordered pairs of values $`a,b`$, of the nonnegative expressions
```math
 a^3+b^3-9ab(a+b)+16(ab)^{3/2}
 =(\sqrt a-\sqrt b)^4(a+4\sqrt{ab}+b).
```
Apply Hölder's inequality. The resulting bilinear estimate iterates by conditioning on one coordinate and applying the previous estimate on the others, with the $`L^{3/2}`$ norms as new inputs.

We have $`\mathbb EZ=p`$. To compute $`\mathbb EZ^2`$, make two independent choices in the same random grouping. Their intersection size has law $`B_j=\Pr(\mathrm{Bin}(t,1/3)=j)`$. Write
```math
 H_j=\binom tj\binom{2t}{t-j}\big/\binom{3t}t
```
for the intersection law of two independent uniform $`t`$-subsets of $`K`$. Conditional on the overlap, both constructions give uniform pairs of that overlap by permutation symmetry. For some $`v\gt1`$,
```math
 \sum_j H_j(B_j/H_j)^v=O(1).
```
In fact for $`x=(j-t/3)/\sqrt t`$, Stirling's formula gives $`B_j\le C_1t^{-1/2}e^{-c_1 x^2}`$ and $`H_j\ge c_2t^{-1/2}e^{-C_2 x^2}`$. In the middle range $`t/6\le j\le 2t/3`$ use the bounded second derivatives of the entropy exponents there, with the binomial exponent strictly concave and both maximized at $`t/3`$. Outside it use the exponential binomial tail and $`H_j\ge1/\binom{3t}t`$, adjusting constants. Take $`v`$ sufficiently near one.

If $`r_j`$ is the conditional probability of two members at overlap $`j`$, then $`r_j\le p`$ and $`\sum H_j r_j=p^2`$. Hölder with $`v'=v/(v-1)`$ gives $`\mathbb E Z^2=\sum B_j r_j\le C_3 p^{1+1/v'}`$. Consequently
$`\mathbb E Z^{4/3}\le(\mathbb EZ)^{2/3}(\mathbb EZ^2)^{1/3}`$, proving (8).

Every disjoint pair extends to a partition and hence shares a label. The probability of sharing an infrequent label is at most $`4Ct e^{-\gamma\xi t}`$ by (8). For frequent labels of density at most $`a`$, it is at most $`(3+o(1))Ca^\gamma`$ by (6) and (8). For fixed $`a\gt0`$, the remaining labels have total density at most $`1+o(1)`$ by (6), (7) and inclusion-exclusion, since there are boundedly many.

For a label of density $`p`$, the probability of sharing it in a disjoint pair is at most $`p^2+p(1-p)/2`$. Indeed, on the layer, the disjointness operator acts on the indicator of containing a given $`j`$-set by sending it to $`(t)_j/(2t)_j`$ times the indicator of avoiding it. Expanding this indicator by inclusion-exclusion shows that on the quotient of degree $`j`$ by lower degrees the action is scalar $`(-1)^j(t)_j/(2t)_j`$. These spaces exhaust the layer at $`j=t`$. Self-adjointness and the bound $`1/2`$ on the absolute nonconstant eigenvalues give the estimate.

Thus if all densities are at most $`1-b`$ for some fixed $`b\gt0`$, the total probability of sharing a label of density above $`a`$ is at most $`(1-b/2)(1+o(1))`$. Choose $`a`$ small enough to make the other contributions less than $`b/4`$. This is impossible. We obtain a label $`y`$ with
```math
 \Pr(y\in P_S)=1-o(1),\qquad \max_{i\ne y}\Pr(i\in P_S)=o(1), \tag{9}
```
the second assertion following from (7).

## 4. A constant lower bound for pairs in a half layer

We will also need a lower bound independent of $`t`$ in one case. If $`\mathcal D`$ has density at least a fixed $`c\gt0`$ among $`t`$-sets on $`2t`$ points, a uniformly random pair of these sets with intersection size $`f`$ belongs to $`\mathcal D\times\mathcal D`$ with probability bounded below in terms of $`c`$.

First consider the binary cube of dimension $`m`$ and even Hamming distance $`d`$ with $`d/m\to 2/3`$. Let $`\rho=1-2d/m`$. On a character of weight $`j`$ the distance operator has eigenvalue $`K_j`$ equal to the expected product of $`j`$ signs sampled without replacement from $`m-d`$ pluses and $`d`$ minuses. In particular
```math
 K_j=\rho^j+o(1)\quad (0\le j\le m/2)
```
uniformly, and $`K_{m-j}=K_j`$. For fixed $`j`$ the estimate follows by comparison with sampling with replacement. To see the uniformity, pair the $`j`$ sampled positions with $`j`$ unsampled positions in a random permutation of the signs. Any mixed pair cancels the expectation by swapping. During the first $`\min(j,\lfloor m/10\rfloor)`$ pair exposures, each sign has a proportion bounded below, so the probability of no mixed pair tends to zero whenever $`j\to\infty`$.

Let $`T_\rho`$ be the operator for independent binary noise of correlation $`\rho`$ per coordinate, and $`\chi`$ the full parity character. The distance operator therefore differs by $`o(1)`$ in operator norm on normalized $`L^2`$ from
```math
 g\longmapsto T_\rho g+\chi T_\rho(\chi g).
```
For nonnegative $`g,h`$ and $`|\rho|\le1/2`$,
```math
 \langle g,T_\rho h\rangle\ge(\mathbb E\sqrt g)^2(\mathbb E\sqrt h)^2.
```
In one coordinate normalize the means to one and write the two functions as $`1+ux,1+vx`$ on signs. The left side is at least $`1-|uv|/2`$. The right side is at most $`\sqrt{(1-u^2/2)(1-v^2/2)}\le1-|uv|/2`$, by squaring each factor. The bilinear inequality iterates by conditioning. If $`g`$ is the indicator of a family restricted to its denser parity class, then $`\chi g=\pm g`$. Thus for a family of density at least $`c`$ the exact distance pair probability is at least $`2(c/2)^4-o(1)`$ by retaining just those pairs.

To pass to the layer, let $`D=t-f`$. If $`D`$ is even, randomly pair the $`2t`$ points. With probability bounded below the family among words choosing one per pair has density at least $`c/2`$, by averaging. Use the cube assertion with $`d=D`$ and then average. The generated ordered pair has the desired law by symmetry.

If $`D`$ is odd, take a fixed integer $`R`$ such that $`R+1\ge4/c`$. Reserve $`2R`$ random points and randomly pair the rest. In the reserved block fix a random $`(R-1)`$-subset and complete it by one of the remaining $`R+1`$ points. Each choice of this last point is a row of a cube of dimension $`t-R`$. With probability at least $`c/2`$ the mean density over the rows is at least $`c/2`$. On that event some two distinct rows have a common set of words of density bounded below in terms of $`c`$. Indeed if a random word occurs in $`Z`$ rows, $`\mathbb E Z\ge (R+1)c/2\ge2`$, so $`\mathbb E[Z(Z-1)]\ge(\mathbb E Z)(\mathbb E Z-1)`$. Choose a uniform ordered pair of distinct rows, so hitting such a pair has probability bounded below. Apply the cube assertion to the common words at even distance $`D-1`$. The two reserved sets differ by one exchange. Once again the unconditioned ordered pair of full sets, using uniform rows and a uniform distance pair before testing membership, has exactly the required law.

## 5. From almost all to exponentially few exceptions

Continue with any fixed choice of representatives giving (9), and let $`\mathcal B`$ be the holes whose representative lacks $`y`$. Write $`b`$ for their density. For some absolute $`\eta\gt0`$ we claim that eventually
```math
 b\le e^{-\eta t}. \tag{10}
```

Suppose otherwise along a subsequence, with $`\eta\lt\min(\kappa/3,\gamma\xi)`$. For a uniform disjoint pair $`Q,T`$, condition on $`Q\in\mathcal B`$. By (8) the chance of $`T\in\mathcal B`$ is at most $`Cb^\gamma=o(1)`$. By (6) and the bound on sharing an infrequent label, with probability $`1-o(1)`$ the hole $`Q`$ has at most three frequent labels and shares one with $`T`$. All frequencies here are on the full layer. Hence we may fix a hole $`Q\in\mathcal B`$ and a label $`i\in P_Q`$ such that on $`V=K\setminus Q`$ at least one fourth of the $`t`$-sets carry both $`i`$ and $`y`$.

Take $`T,U`$ uniformly on $`V`$ with $`|T\cap U|=f`$. By Section 4 the probability that both carry $`i,y`$ is bounded below. Put
```math
 W=T\cap U,\qquad R=V\setminus(T\cup U),\qquad |R|=|W|=f.
```
Choose an integer $`l`$ uniformly from zero to $`\lfloor\sqrt t\rfloor`$. Make a third hole $`C`$ from $`W`$, a uniform $`(f-l)`$-subset of $`R`$ and a uniform $`(t-2f+l)`$-subset of $`Q`$, with independent choices given the previous data. With $`T,U`$ this forms a sunflower of core size $`f`$.

We show that with probability $`1-o(1)`$, $`C`$ carries $`y`$ and shares no other label with $`T`$. The law of $`C`$ is bounded by a constant times uniform on the full layer. Indeed each of the $`\lfloor\sqrt t\rfloor+1`$ values of $`|C\cap Q|`$ has uniform-layer probability $`\gg t^{-1/2}`$ by the Stirling estimate in Section 3, and conditional on that value the law is uniform by symmetry. This proves the first assertion.

Here are details for the shared labels. For fixed $`l`$, the law of $`T,C\cap V`$ is uniform among sets in the $`t`$-layer and the $`(2f-l)`$-layer of $`V`$ with overlap $`f`$. The $`Q`$ part is independent. The probability of this overlap for independent sets on these layers is
```math
 P=\binom tf\binom t{f-l}\big/\binom{2t}{2f-l}\gg t^{-1/2}
```
uniformly, again by Stirling since it is within $`\sqrt t`$ of the mean. Thus the joint law of $`T,C`$ is bounded by $`O(\sqrt t)`$ times the product of its marginals, also after mixing over $`l`$.

Moreover, for two indicator functions of $`T,C`$ with respective means $`a,d_l`$ at fixed $`l`$, their covariance is at most
```math
 O(t^{-1/4})\sqrt{a d_l} \tag{11}
```
in absolute value. Average over the independent part on $`Q`$ first. The conditional expectation operator between the two layers of $`V`$ has sum of squared singular values $`1/P=O(\sqrt t)`$, since its kernel for the uniform measures is $`1/P`$ on the specified overlap and zero elsewhere. It preserves constants in both directions. On the perpendicular subspace any positive singular value has multiplicity at least $`t`$. Indeed its squared eigenspace for the operator times its adjoint is invariant under all permutations of $`V`$. Diagonalize the actions of $`t`$ disjoint transpositions simultaneously there. If a simultaneous sign pattern has between one and $`t-1`$ minus signs, permuting the pairs gives at least $`t`$ patterns. Otherwise each product of two disjoint transpositions acts trivially, by conjugacy. Their products include every three-cycle, using an auxiliary disjoint transposition twice. The even permutations are transitive on the layer, so only constants could remain. This proves the multiplicity assertion and (11).

Write $`a_j,d_j`$ for the marginal probabilities of label $`j`$ on $`T,C`$ after mixing. Labels with either probability below $`e^{-\xi t}`$ contribute $`O(t^{3/2}e^{-\xi t})`$ to the chance of a match by the product bound and the two label budgets. Among the others, $`\sum a_j\le3+o(1)`$ by (6) on $`V`$, and $`\sum d_j\le 3+o(1)`$ by the proof of (6) and domination by the full layer. Indeed four prescribed labels have probability at most a constant times $`e^{-\kappa t}`$ there. By (9), $`\max_{j\ne y}d_j=o(1)`$. Averaging (11) by concavity of the square root, then summing and applying Cauchy–Schwarz, bounds the probability of a match other than $`y`$ on the retained labels by
```math
 \sum_{j\ne y}a_j d_j+O(t^{-1/4})\sum_{j\ne y}\sqrt{a_j d_j}=o(1).
```

We may therefore realize both $`T,U`$ carrying $`i,y`$ and $`C`$ carrying $`y`$ with no other label shared with $`T`$. The triple has one common label, at most $`t-3f`$. In (3) with $`q=f`$ the budget is two, whereas $`y`$ contributes two and $`i`$ at least one. This proves (10).

## 6. Eliminating the last exception

First let $`\mathcal B_*`$ consist of the holes for which **some** representative lacks $`y`$. Partition this collection into two nearly equal parts. For each part in turn, change the representatives on that part to lack $`y`$ and keep all other original representatives. By (9) each new choice has a label on almost all holes. It must be $`y`$, since every other original label had density $`o(1)`$ and at most half the layer plus one hole changed. Applying (10) to both choices gives
```math
 b_*=\Pr(Q\in\mathcal B_*)\le 2e^{-\eta t}. \tag{12}
```
Fix representatives lacking $`y`$ whenever possible, so the exceptional family for this choice is exactly $`\mathcal B_*`$.

We record an estimate for $`Q,D`$ uniform among pairs of holes with fixed overlap $`j=t/3+O(1)`$ or $`j=2t/3+O(1)`$. If $`b_*\gt0`$, then for some constant $`c_0\gt0`$
```math
 \Pr(D\in\mathcal B_*\mid Q\in\mathcal B_*)\le e^{-c_0t}. \tag{13}
```
To prove it, start with independent coordinate pairs of bits. Each bit has mean $`1/3`$ and the probability of two ones is $`j/(3t)`$. Conditioning on the four cell counts $`j,t-j,t-j,t+j`$ gives the pair law in question and costs a factor $`O(t^{3/2})`$ by Stirling. A single unconditioned set lies in $`\mathcal B_*`$ with probability at most $`b_*`$.

For the one-coordinate law there is a fixed $`p\lt2`$, $`p\gt1`$, such that for nonnegative functions
```math
 \mathbb E[g(X)h(Y)]\le\|g\|_p\|h\|_p .
```
Indeed the absolute correlation is at most $`0.6`$ for all large $`t`$ and the four cell probabilities are bounded away from zero. Normalize both means to one, omitting zero functions. Near constants write the functions as $`1+uZ,1+vZ'`$ for the corresponding centered unit-variance bits. The left side is at most $`1+0.3(u^2+v^2)`$. Each norm is $`1+(p-1)u^2/2+O(|u|^3)`$ or its counterpart, uniformly for $`1.8\le p\le2`$. Away from this neighborhood the inequality at $`p=2`$ is strict by Cauchy–Schwarz and full support. Compactness gives the claimed $`p`$. Iterate the bilinear inequality over the independent coordinates as in Section 3. The conditional probability in (13) is at most $`O(t^{3/2})b_*^{2/p-1}`$, proving the assertion by (12).

Now suppose $`\mathcal B_*`$ is nonempty. Choose $`Q`$ uniformly among all holes and condition on $`Q\in\mathcal B_*`$. Write $`V=K\setminus Q`$. By (8) and (12), for at least half these $`Q`$ at least half the $`t`$-sets of $`V`$ carry $`y`$. Every one of them shares some label with $`Q`$ by the partition property. Since $`|P_Q|\le4t`$, for each such $`Q`$ there is a label $`i\in P_Q`$ such that at least $`1/(8t)`$ of the holes in $`V`$ carry $`i,y`$.

Put $`q=f-1`$. Sample $`T,U`$ uniformly among holes in $`V`$ with overlap $`q`$. By the supersaturation statement at the start of Section 3, the probability of both carrying such $`i,y`$ is at least $`e^{-o(t)}`$, including the cost of selecting a suitable $`Q`$. Regardless of their labels, set
```math
 W=T\cap U,\qquad R=V\setminus(T\cup U),\qquad
 C=W\cup R\cup Z,
```
where $`Z`$ is a uniform $`(t-2q)`$-subset of $`Q`$. Then $`T,U,C`$ form a sunflower of core size $`q`$, and its three edges have common core points exactly $`Q\setminus Z`$. By (13) and symmetry, the chance that $`C`$ lacks $`y`$ is exponentially small, since $`|Q\cap C|=t-2q=t/3+O(1)`$.

Assume both $`T,U`$ carry $`i,y`$ and $`C`$ carries $`y`$. The first three edges already have label excess at least three. The pair rule bounds the number of common labels by three, so (3) applies. Their only common label is $`y`$, since another would give excess at least four. Let
```math
 P=W\cup(Q\setminus Z)\cup J,\qquad
 |J|=t-1-3q ,
```
where $`J`$ is chosen uniformly from the remaining core points, independently of labels. This gives $`|P|=t-1`$, since $`|Q\setminus Z|=2q`$. An edge avoiding $`P`$ and $`y`$ exists, and completes the quartet with empty common intersection. By (3) it must have exactly $`2t`$ core hits. Therefore at least one of the $`2t+1`$ holes extending $`P`$ belongs to $`\mathcal B_*`$.

Yet for a uniform extension $`D`$ of $`P`$ by one point,
```math
 2q\le |D\cap Q|\le 2q+t-3q=2t/3+O(1).
```
Conditional on $`Q`$ and the overlap, this is a uniform hole at that overlap by symmetry. All the sampling after $`Q`$ used the sets alone, without conditioning on any of the listed label events. By (13) the probability that **any** extension is exceptional is at most $`(2t+1)e^{-c_0t}`$. Together with the bound for $`C`$, this contradicts the $`e^{-o(t)}`$ probability above.

We conclude that $`\mathcal B_*`$ is empty. Every edge with exactly $`2t`$ hits on $`K`$ carries $`y`$, and every other edge hits $`K`$ more often. The set $`K\cup\{y\}`$ contradicts the case $`a=1`$ of Section 1. This proves the theorem.
