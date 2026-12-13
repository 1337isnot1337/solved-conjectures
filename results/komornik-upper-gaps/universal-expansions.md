# Universal binary expansions below the golden ratio without exact overlaps

Let $`1\lt q\lt\varphi=(1+\sqrt5)/2`$ and $`R=1/(q-1)`$. A binary expansion of $`x\in[0,R]`$ is a sequence $`a_i\in\{0,1\}`$ with $`x=\sum_{i\ge1}a_i q^{-i}`$. It is universal if it contains every finite binary word.

**Theorem.** Suppose that distinct binary words of the same length always give distinct sums of nonnegative powers of $q$. Then **every** $`x\in(0,R)`$ has a universal binary expansion.

Equivalently, a single interior point without a universal expansion forces $q$ to be a root of a nonzero polynomial with coefficients in $`\{-1,0,1\}`$. In particular the possible exceptional bases form a countable set of algebraic units. After removing powers of the variable and changing sign, the polynomial is monic with constant coefficient $`\pm1`$. The theorem includes every rational and every transcendental base in the stated interval.

This proves a consequence of [Komornik's conjecture](https://arxiv.org/pdf/1103.4508v1#page=14) across the full open interval under the no-overlap hypothesis. [Baker, Proposition 2.3 and Theorem 2.4](https://arxiv.org/pdf/1212.1349v2#page=4) relates universal expansions to dense remainders and to vanishing upper gaps. See also [Dajani and Jiang, Conjecture 1.2 and the discussion following it](https://arxiv.org/pdf/1703.02172#page=3). [Sidorov, Theorem 1.4](https://arxiv.org/pdf/math/0209247#page=3) gives universal expansions for almost every **point** at each fixed base. Here we can prescribe the point.

The proof controls the union over digit depths. It leaves open whether gaps between consecutive distinct binary sums tend to zero, even under the hypothesis of the theorem.

## 1. Growth under finitely many translations

A compact set $`K\subset\mathbb R`$ is uniformly porous if there is $`\theta>0`$ such that every bounded interval of positive length contains an open subinterval of relative length at least $`\theta`$ missing $K$. Write $`K_r=K+[-r,r]`$ and let $`\lambda`$ denote length.

**Translation lemma.** There is $`\gamma>0`$ depending only on the porosity constant such that for every nonempty finite $`B\subset\mathbb R`$ and all sufficiently small $`r>0`$,

```math
\lambda(A+B)\ge |B|^\gamma\lambda(A)
```

whenever $A$ is a Borel subset of a translate of $`K_r`$. The threshold for $r$ may depend on $B$. The exponent has no dependence on the spacings in $B$.

### Extracting separated branches

We give the metric Ramsey step explicitly, using the random partitions of [Mendel and Naor](https://web.math.princeton.edu/~naor/homepage%20files/ramseypart-focs.pdf) as a model. Put $`N=|B|\ge2`$. A subset of at least $`N^{1/(4D)}`$ points, with $`D=10241`$, admits a binary tree with these points as leaves. At each split the two sets of descendant points are ordered from left to right. All differences of a right point and a left point lie in $`[d,2d]`$ for some $`d>0`$ depending on the split.

To see this, take consecutive scales $`s=256^j`$ from a scale larger than the diameter down to one with $`4s`$ smaller than the minimum spacing. Independently at each scale take a uniform random permutation of $B$ and a radius $u$ with $`\log u`$ uniform on $`[\log s,\log(2s)]`$. Assign each point to the first point of the permutation within distance $u$. Cells have diameter at most $`4s`$.

For $`x\in B`$ put $`m_x(t)=|B\cap[x-t,x+t]|`$. At a scale keep $x$ if the first point within $`1.1u`$ is within $`0.9u`$. Given $u$ this has probability $`m_x(0.9u)/m_x(1.1u)`$. When this happens, all points within $`s/10`$ of $x$ are assigned to the same cell as $x$ by the triangle inequality.

The negative logarithm of the probability that $x$ is kept at **all** scales is at most

```math
\frac{1}{\log 2}\int_0^\infty
 \big(\log m_x(1.1u)-\log m_x(0.9u)\big)\,\frac{du}{u}
=\frac{\log(11/9)}{\log 2}\log N
\lt \tfrac12\log N .
```

Indeed, use independence and Jensen's inequality for the negative logarithm, then enlarge the disjoint integration ranges to the whole positive axis. Each jump of $`\log m_x`$ contributes its size times $`\log(11/9)`$ to the integral. Some realization keeps at least $`\sqrt N`$ points.

Refine the partitions successively on the surviving points, from coarse to fine. Within a parent, children at scale $s$ have mutual distances greater than $`s/10`$. There are at most $D$ children since the parent has diameter at most $`4\cdot256s`$. We can retain branching only at alternate levels and still keep at least the square root of the number of leaves. In fact, compute the two optimal leaf counts for the two choices of parity. At a node one count sums the corresponding child counts and the other takes a maximum. Their product dominates the sum of the child products and hence the original leaf count.

Now the descendants in each retained child have diameter at most $`4s/256`$ since at the next finer level there is no branching. At the last level they are singletons. Thus two children are ordered and their cross differences have ratio less than two. Finally, at each node keep the two largest child subtrees by leaf count, or the only one if there is just one. This retains at least the $`1/D`$ power of the leaf count by induction. Indeed if the two largest counts are $`a\ge b>0`$, then $`(a^{1/D}+b^{1/D})^D\ge a+(D-1)b`$ by the binomial theorem. Suppress unary nodes. This proves the extraction.

### Cutting the translation graph

Choose an integer $`M>4/\theta`$. Take $r$ smaller than one tenth of the minimum spacing of $B$. For any split in the tree, no sequence in $A$ has $M$ consecutive increments in $`[d,2d]`$. Otherwise its span is at least $`Md`$. The porosity hole for the translated $K$ in that span, shortened by $r$ at each end, would have length greater than $`2d`$ and miss $A$, which is impossible.

For a subtree with leaf set $C$ we claim

```math
\lambda(A+C)\ge |C|^{1/M}\lambda(A).
```

The claim is immediate at a leaf. At an internal node with left and right leaf sets $`C_0,C_1`$, put an arrow $`a\to a'`$ in $A$ whenever $`a+c_1=a'+c_0`$ for some $`c_i\in C_i`$. All arrows are increments in the indicated range. Give each point the maximum length of a path ending there, an integer from 0 through $`M-1`$. The height classes are Borel since there are only finitely many possible steps and bounded path lengths.

For each $`0\le i\lt M`$ the sum of the points of height at most $i$ with $`C_0`$ is disjoint from the sum of the points of height at least $i$ with $`C_1`$. An intersection would force an arrow to a point of no greater height. For positive $`\lambda(A)`$ let $`L_i`$ be the fraction of its length at heights at most $i$, with $`L_{-1}=0`$ and $`L_{M-1}=1`$. Applying induction to the two subsets gives

```math
U:=\frac{\lambda(A+C)}{\lambda(A)}
\ge x L_i+y(1-L_{i-1}),
\qquad x=|C_0|^{1/M},\quad y=|C_1|^{1/M}.
```

We may take $`x\ge y`$ by reflecting the sets if necessary. With $`v=y/x`$, iterate $`L_i\le U/x-v+vL_{i-1}`$ to obtain

```math
\frac Ux\ge v+\frac1{1+v+\cdots+v^{M-1}}
=1+\frac{v^M}{1+v+\cdots+v^{M-1}}
\ge 1+\frac{v^M}{M}\ge (1+v^M)^{1/M}.
```

This is the claim, with the zero-measure case automatic. Applying it at the root proves the translation lemma with $`\gamma=1/(4DM)`$. A singleton $B$ needs no spacing condition.

## 2. A compact set of remainders

The two digit maps are $`T_a(x)=qx-a`$ for $`a=0,1`$. Use a word if the remainders stay in $`[0,R]`$. Checking the last one suffices, since the inverse maps $`t\mapsto(t+a)/q`$ send the interval into itself. An interior endpoint likewise ensures that all earlier remainders were interior.

### A uniform supply of branches

Choose $u$ and then $`h>0`$ small enough that

```math
\frac1{q+1}\lt u\lt\frac{R-1}{q},
\qquad qu+1\lt R-2qh.
```

The first interval is nonempty exactly because $`q^2\lt q+1`$. Put $`I=[h,R-h]`$ and $`I'=[qh,R-qh]`$. In centered coordinates $`y=2x-R`$ the moves are $`qy\pm1`$. Choosing the smaller absolute value sends $`t=|y|`$ to $`|qt-1|`$. From $I$ this ends in $`I'`$ because $`\max(1,q(R-2h)-1)=R-2qh`$. While $`u\le t\le R-2h`$ the decrease is strictly positive and uniformly bounded below. This move also brings any interior starting point into $I$ in finite time by the same argument on a compact interval depending on the start.

Once $`t\le u`$, **both** moves land in $`I'`$. Consequently there is a fixed block length $m$ for which every point of $I$ has at least two different words of length $m$ ending in $`I'`$. Move to the central region, take the two choices and pad to length $m$ with the smaller-absolute-value choice. Repetition and padding give at least $`2^{\lfloor k/m\rfloor}`$ words of length $k$ ending in $`I'`$ for all $`k\ge1`$. Under the hypothesis of the theorem their endpoints are distinct.

### Porosity of an avoidance set

Fix a nonempty open interval $`J\subset(0,R)`$. Let $F$ be the set of points of $`[0,R]`$ from which no finite word, including the empty word, ends in $J$. This is closed since reaching $J$ is an open condition. Every allowed continuation from $F$ stays in $F$. If $F$ has an interior starting point (a point of $`(0,R)`$), the preceding paragraph makes $`K=F\cap I`$ nonempty.

This compact $K$ is uniformly porous. Consider any interval of length $`\ell\le4R`$. If the middle half misses $K$ we are done. Otherwise take $`x\in K`$ there and the least nonnegative $n$ with $`R q^{-n}\le\ell/4`$. Any allowed word of length $n$ at $x$ gives an inverse image of $`[0,R]`$ of length $`Rq^{-n}`$ containing $x$, hence inside the interval. The inverse image of $J$ misses $K$ and has length at least $`\ell\lambda(J)/(4qR)`$. For longer intervals use $`K\subset[0,R]`$ to take an exterior hole of relative length at least $`1/4`$.

## 3. Copying a small piece and counting

For $`r>0`$ write $`P(r)=\lambda(K_r)/r`$. If $K$ is nonempty then

```math
d=\limsup_{r\downarrow0}\frac{\log P(r)}{\log(1/r)}
\quad\text{belongs to }[0,1].
```

Fix $`k\ge1`$ and cover $K$ by at most $`C P(q^{-k})`$ compact pieces of diameter at most $`(q-1)h q^{-k}`$, with $C$ independent of $k$. For example intersect with closed grid intervals of length $`\min((q-1)h,1)q^{-k}`$. Each occupied grid interval is contained in $`K_{q^{-k}}`$ and their interiors are disjoint.

For each piece $E$ choose $`x\in E`$ and the above words of length $k$ at $x$. Write $B$ for their set of endpoints. For every $`z\in E`$ these same words have endpoints $`q^k(z-x)+B`$ lying in $I$ because the margin between $`I'`$ and the ends of $I$ is $`(q-1)h`$. The endpoints therefore belong to $K$. With $`A=(q^k(E-x))_r`$ we have $`A+B\subset K_r`$. In particular $A$ lies in a translate of $`K_r`$.

Apply the translation lemma. For this fixed $k$ there are finitely many pieces, so the bound works for all sufficiently small $r$ simultaneously. Since $`\lambda(A)=q^k\lambda(E_{r q^{-k}})`$, it gives

```math
\frac{\lambda(E_{r q^{-k}})}{r q^{-k}}
\le 2^{-\gamma\lfloor k/m\rfloor}P(r).
```

Summing the covers of $`K_{r q^{-k}}`$ yields

```math
P(r q^{-k})\le C P(q^{-k})\,2^{-\gamma\lfloor k/m\rfloor}P(r).
```

Iterate at fixed $k$. To cover all small radii start anywhere in $`[r_0 q^{-k},r_0]`$ with $r_0$ below the threshold for $k$. On that fixed interval $P$ is bounded. Taking the upper limit gives

```math
d\le \frac{\log(CP(q^{-k}))-\gamma\lfloor k/m\rfloor\log 2}{k\log q}.
```

The upper limit of the right side as $`k\to\infty`$ is at most $`d-\gamma\log 2/(m\log q)`$, a contradiction. No estimate on how quickly the spacings of the finite sums decrease was required.

Thus every interior orbit hits every nonempty open interval in the interior. To place a specified word next, first reach the inverse image of $`(0,R)`$ under that word, then use the word. Enumerating all words and repeating this procedure gives one universal expansion. The error after $n$ digits is at most $`Rq^{-n}`$.

## 4. What this says about the gaps

Put $`X=\{\sum_{i=0}^{n-1}a_iq^i:n\ge0,\ a_i\in\{0,1\}\}`$. The theorem gives a bounded choice of scales. For every $`\epsilon>0`$ there is an integer $L$ such that for every sufficiently large real $z$,

```math
0\lt q^{-i}z-p\lt\epsilon
\quad\text{for some }0\le i\le L,\quad p\in X.
```

Indeed the open sets of points reaching $`(0,\min(\epsilon,R))`$ cover $I$, so the required word lengths on $I$ have a common bound $L$. Our choice of $h$ gives an interval $I$ longer than one. Consecutive gaps of $X$ are at most one. The finite digit sets have this property inductively since the next set adds a translate by $`q^n`$ and the old maximum $`R(q^n-1)`$ is at least $`q^n-1`$. Hence $`z/q^L-p_0\in I`$ for some $`p_0\in X`$ when $z$ is large. Applying a word of length $`j\le L`$ gives the assertion with $`i=L-j`$ since multiplying $`p_0`$ by $`q^j`$ leaves the lowest $j$ places free.

The original question requires approximation at $`i=0`$. Rescaling back can multiply the error by $`q^L`$, and $L$ depends on $`\epsilon`$. The argument gives no vanishing upper-gap conclusion from this bound alone.

## Checks and scope

The [finite checker](check-universal.py) sweeps exact rational intervals for every binary word of a prescribed length. It finds a minimum of three endpoints in $`I'`$ over **all** starts in $I$ for $`(q,h,k)=(3/2,1/16,9)`$ and $`(8/5,1/100,13)`$. It also checks the height cut and the counting-measure version of the tree inequality for 15,345 pairs of nonempty subsets of $`\{0,\ldots,9\}`$ and $`\{0,1,4,5\}`$, using all positive shift differences to bound path lengths. These are cross-checks. The proof for all depths and real parameters is written above.

For related dimension growth under addition see [Fraser, Howroyd and Yu, Theorem 2.1](https://arxiv.org/pdf/1802.03324#page=3) and [Hochman's inverse entropy theorem](https://arxiv.org/pdf/1212.1873#page=15). Here the number of shifts at a **fixed** depth matters even if their spacings at successive depths decrease extremely fast. The proof of the translation estimate is included in full.

This is a partial result for [the upper-gap project](https://github.com/1337isnot1337/solved-conjectures/issues/1759). There is no independent mathematical review or Lean verification.
