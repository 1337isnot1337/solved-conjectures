# Conjugate restrictions for universal expansions

Let $`1\lt q\lt\varphi=(1+\sqrt5)/2`$ and $`R=1/(q-1)`$. Call the base exceptional here if at least one point of $`(0,R)`$ has no binary expansion $`x=\sum_{i\ge1}a_i q^{-i}`$ containing every finite binary word.

**Theorem.** Every exceptional base is a **Perron unit**. It is an algebraic unit strictly larger in modulus than every other conjugate. In addition, all its other **real** conjugates have modulus less than one. On each compact subinterval of $`(1,\varphi)`$ there is a constant $`\rho\lt1`$ such that every other conjugate of every exceptional base there has modulus at most $`\rho q`$.

In particular every interior point has a universal expansion at any totally real non-Pisot base in this range. For a particular $q$ it suffices to find just one other real conjugate of modulus greater than one, even if $q$ admits exact overlaps. The [previous theorem](universal-expansions.md) handled all bases without exact overlaps.

This concerns the universal-expansion question discussed just before [Sidorov, Theorem 1.4](https://arxiv.org/pdf/math/0209247#page=3). [Bandt, Theorem 7](https://arxiv.org/pdf/1509.08672#page=19) proves a weak Perron condition for a finite branching orbit. We allow infinite orbits and start with failure of universality. This is still a partial result for [Komornik's question](https://arxiv.org/pdf/1103.4508v1#page=14). Vanishing upper gaps imply universality by [Baker, Theorem 2.4](https://arxiv.org/pdf/1212.1349v2#page=4). We do not prove the converse.

## 1. A single address value at each expanding conjugate

The digit maps are $`T_a x=qx-a`$, with $`a=0,1`$. An interior path stays in $`(0,R)`$ at all times. Its address value at $`\xi`$, for $`|\xi|>1`$, is $`\sum_{i\ge1}a_i\xi^{-i}`$. Every interior point has an infinite interior path. A finite word giving an interior endpoint has only interior predecessors by the inverse maps.

Suppose $q$ is exceptional. By the [no-overlap theorem](universal-expansions.md) it satisfies a nonzero polynomial with coefficients in $`\{-1,0,1\}`$, so is an algebraic unit. We claim there is an interior point $`x_0`$ such that for **every** conjugate $`\xi`$ with $`|\xi|>1`$, all infinite interior paths from $`x_0`$ have the same address value at $`\xi`$.

Use the compact avoidance set in Sections 2 and 3 of the previous proof. Some point misses an open interval under all finite digit moves, since otherwise one could successively insert all words. For such an interval the closed set of points missing it is preserved under allowed digit moves. Its intersection $K$ with a sufficiently large core $`I=[h,R-h]`$ is nonempty and uniformly porous. Put $`I'=[qh,R-qh]`$. From any interior point an interior word reaches the interior of $`I'`$ and further moves can keep the point there. Indeed the smaller-absolute-value choice in the coordinate $`2x-R`$ does this for sufficiently small $h$.

Suppose the claim fails at every point of $K$. At each such point take two infinite interior paths separated at some expanding conjugate. Take prefixes so long that their address values there remain distinct under **any** continuations. This is possible by the geometric tail bound $`|\xi|^{-n}/(|\xi|-1)`$ after $n$ digits. Extend each prefix to finish in the interior of $`I'`$ and make their lengths equal by padding. Both choices work on an open neighbourhood of the point.

A finite subcover and more padding give a common length $m$. At each point of $K$ we can select the two words once and for all. Concatenating $j$ blocks gives at least $`2^j`$ **distinct endpoints** in $`K\cap I'`$. Indeed two choices which first differ at one block cannot end at the same point. Such equality would give a polynomial relation at $q$ between the two suffixes starting at that block, hence the same relation at the conjugate which separated the paths there. Append the same infinite tail to both to contradict separation.

Section 3 of the previous proof uses precisely this endpoint count. For clarity, with $`P(r)=\lambda(K+[-r,r])/r`$, its copying and translation estimate gives, at each fixed $`k=jm`$ and all sufficiently small $r$,

```math
P(rq^{-k})\le C P(q^{-k})2^{-j\gamma}P(r)
```

for $`C,\gamma>0`$ independent of $j$. Iterating at fixed $k$ and then taking the upper limit in $j$ contradicts the definition of $`\limsup_{r\downarrow0}\log P(r)/\log(1/r)`$. This proves the claim.

Fix an expanding conjugate $`\xi\ne q`$ and put $`r=|\xi|`$. Every interior descendant of $`x_0`$ inherits the single address value by prefixing a word. Call this function $H$ on the set $E$ of those descendants, including $`x_0`$. Thus

```math
|H(x)|\le\frac1{r-1},
\qquad H(T_a x)=\xi H(x)-a
```

whenever the move is interior. A point of $E$ in the open switch interval $`S=(1/q,R/q)`$ has both moves. There is such a point $w$ by the centering argument in Section 2 of the previous proof. In fact we can take

```math
|2w-R|\le \tfrac12\left(\frac1{q+1}+\frac{R-1}q\right).
```

In particular $w$ has a uniform positive distance from both ends of $S$ when $q$ lies in a compact subinterval of $`(1,\varphi)`$.

## 2. Two forbidden regions

We prove the quantitative bounds

```math
|\xi-r|\ge (r-1)^2/R,\qquad |\xi+r|\ge (r-1)^2 .
```

The starting pair $`u_0=qw-1`$, $`v_0=qw`$ in $E$ satisfies

```math
v_0-u_0=H(v_0)-H(u_0)=1.
```

At any interior point call the choice of digit 1 whenever $`x>1/q`$ and 0 otherwise the high digit rule. The low digit rule takes 0 whenever $`x\lt R/q`$ and 1 otherwise. These choices deliberately keep the paths interior at equalities.

### Near the positive real axis

Apply the high digit rule to $u_n$ and the low digit rule to $v_n$. Put $`d_n=v_n-u_n`$ and $`b_n=H(v_n)-H(u_n)`$. Subtraction cancels the digit difference and gives

```math
b_{n+1}-d_{n+1}=\xi(b_n-d_n)+(\xi-q)d_n.
```

The sequences are bounded and $`b_0=d_0`$. Dividing by $`\xi^{n+1}`$ and summing gives $`\sum_{n\ge0}d_n\xi^{-n}=0`$.

Every partial sum of the $d_n$ is at least one. To see this, if $`R\ge2`$, a nonnegative difference could become negative only by subtracting 1 from $`qd_n`$. But this requires $`v_n\ge R/q`$ and $`u_n\le1/q`$, hence $`qd_n\ge R-1\ge1`$.

If $`R\lt2`$, we have $`u_n\le1`$ and $`v_n\ge R-1`$ throughout. Indeed these bounds hold initially and are preserved by the rules, using $`q-1\lt1`$ and reflection about $`R/2`$. Thus $`d_n\ge R-2`$. A negative difference has $`u_n>v_n\ge R-1>1/q`$ and $`v_n\lt1\lt R/q`$. It is followed by $`qd_n+1>0`$ since $`q(2-R)\lt1`$. Hence negative differences are isolated. The preceding difference is $`(1+d_n)/q\ge(R-1)/q>2-R`$, where the last inequality uses $`R>q`$. Pair each negative term with its predecessor. The initial 1 remains since $`d_1\ge q-1>0`$.

It follows by summation by parts that $`\sum d_n r^{-n}\ge1`$. For $`|z|=|z'|=r`$,

```math
|z^{-n}-(z')^{-n}|\le n r^{-n-1}|z-z'|.
```

Comparing the two sums at $r$ and $`\xi`$ and using $`|d_n|\le R`$ gives $`1\le R|r-\xi|/(r-1)^2`$.

### Near the negative real axis

Start afresh at the same pair. At even indices $n$ apply the high digit rule to $v_n$ and the low rule to $u_n$. At odd indices reverse the rules. Consider the two sequences of points

```math
(y_n,z_n)=
\begin{cases}
(v_n,R-u_n)& n\text{ even},
\\ (R-v_n,u_n)& n\text{ odd}.
\end{cases}
```

Both follow $`x\mapsto R-qx+D(x)`$, where $`D(x)=1`$ if $`x>1/q`$ and 0 otherwise. Each starts above 1. In each sequence the $D$ digits therefore start with 1 and never have two consecutive zeros, since $`D(x)=0`$ gives $`R-qx\ge R-1>1/q`$.

Write $`e_n=D(y_n)+D(z_n)-1`$. Each partial sum of the $e_n$ is nonnegative because in each initial string of either sequence there are at least as many ones as zeros. The actual digit difference, in the order $`v_n,u_n`$, is $`(-1)^n e_n`$. Consequently

```math
1=\sum_{n\ge0}(-1)^n e_n \xi^{-n-1},
\qquad
\sum_{n\ge0}(-1)^n e_n (-r)^{-n-1}
=-\sum_{n\ge0} e_n r^{-n-1}\le0.
```

The same comparison, now using $`|e_n|\le1`$, gives $`1\le|\xi+r|/(r-1)^2`$. This proves both bounds. In particular no other expanding conjugate is real. A real conjugate of modulus one would be the rational number 1 or $`-1`$, impossible by irreducibility.

## 3. A maximal divided difference

Put $`\alpha=\log r/\log q>0`$. We will prove that $`\alpha\lt1`$ and cannot approach one when $q$ stays in a compact subinterval.

For $`a\lt b`$ in $E$ consider

```math
\frac{|H(b)-H(a)|}{(b-a)^\alpha}.
```

A common interior digit preserves this ratio, since $`q^\alpha=r`$. Repeated use of common digits must stop because the distance grows by $q$. At that point $`a\le1/q`$ and $`b\ge R/q`$, hence $`b-a\ge(R-1)/q`$. Thus the supremum $M$ of the ratio is finite. It is positive by the starting pair in Section 2. The function $H$ extends continuously to the closure of $E$. By compactness there are $`a,b`$ in the closure attaining $M$ with $`a\le1/q`$ and $`b\ge R/q`$.

If $`\alpha>1`$, splitting the interval at the point $w$ from Section 1 gives the contradiction

```math
M(b-a)^\alpha\le M((w-a)^\alpha+(b-w)^\alpha)\lt M(b-a)^\alpha .
```

It remains to exclude a sequence of such examples with $`\alpha\to1`$ and $q$ staying in a compact subinterval, including a constant example. In each example take the five points

```math
a,\quad b,\quad w,\quad qa,\quad qw .
```

The fourth belongs to the closure and satisfies $`H(qa)=\xi H(a)`$ by approximation from $E$, since $`a\le1/q\lt R/q`$. This argument includes $`a=0`$. The fifth satisfies the same identity for $w$.

Normalize the images as $`G(t)=(H(t)-H(a))/M`$. These are bounded at all five points by the ratio estimate. Pass to a subsequence on which the bases, conjugates, points and normalized images all converge. Use the same symbols for their limits. Then

```math
|G(t)-G(s)|\le |t-s|,
\qquad |G(b)-G(a)|=b-a,
\qquad G(qw)-G(qa)=\xi(G(w)-G(a)),\qquad |\xi|=q.
```

By equality in the triangle inequality all the listed points in $`[a,b]`$ have images on one straight segment with common slope $`c=(G(b)-G(a))/(b-a)`$ of modulus one. This includes $w$ since it stays strictly in the switch interval. The interval $`[qa,qw]`$ also achieves equality, with slope $`\xi c/q`$.

The two intervals overlap in positive length. Indeed $`a\le qa\le1`$, while $`b\ge R/q>1`$ and $`qw>1`$. The two ends of the overlap are among the five points. Comparing slopes there forces $`\xi=q`$. This is impossible by the first quantitative bound of Section 2, which persists in the limit as $`r\to q>1`$.

This proves the strict Perron condition and a uniform bound below one on $\alpha$ for expanding conjugates on each compact subinterval. Since $q$ there is bounded away from one, this gives the claimed uniform bound for the ratio of moduli. Conjugates of modulus at most one satisfy such a bound immediately.

## 4. An example with an exact overlap

The polynomial

```math
f(X)=X^{12}-X^{11}-X^{10}-X^9+\sum_{j=0}^7 X^j
```

has a root between $`1.42`$ and $`1.43`$ and another between $`1.63`$ and $`1.64`$. They are conjugate. To check this, the signs at the four endpoints in increasing order are $`+,-,-,+`$. Over the field of five elements the polynomial divides $`X^{5^{12}}-X`$ and is relatively prime to both $`X^{5^4}-X`$ and $`X^{5^6}-X`$. Thus every irreducible factor has degree dividing 12 but dividing neither 4 nor 6, so the polynomial is irreducible there and hence over the rationals. Here we used that the roots of $`X^{5^j}-X`$ form the field of order $`5^j`$, whose elements have degrees dividing $j$.

At the smaller root $q$ the equation $`f(q)=0`$ gives an exact overlap. The larger root rules out exceptionality. Thus every interior point has a universal expansion at this particular base above $`\sqrt2`$.

The [exact checker](check-conjugates.py) verifies the four signs and the modular arithmetic. It also checks the partial sums in the two digit arguments at 99 interior switch points for each of five rational bases through 64 steps. These examples supplement the written proof. There is no independent mathematical review or Lean verification.
