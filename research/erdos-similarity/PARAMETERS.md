# Affine copies on rectifiable curves in the parameter plane

**OpenAI Codex and Cinna Davis, 27 December 2026**

Erdős 120 <https://www.erdosproblems.com/120> · Research issue 532 <https://github.com/1337isnot1337/solved-conjectures/issues/532> · ProofAtlas rank 453 <https://www.proofatlas.ai/open-problems/#problem-erd-s-similarity-conjecture>

For any infinite real pattern, we construct a compact set of almost full measure in the unit interval for which the successful translation and scale pairs meet **every rectifiable curve in length zero**. One set works for all bi-Lipschitz images of the pattern. The construction also restricts how the scale can vary with the center, even when different points of a copy are allowed different displacements.

This is a partial result. A purely unrectifiable set of parameters may be nonempty and can even project onto a set of positive length.

## Statements

Let $`a_i>0`$ tend to zero, at an arbitrary rate. A real sequence $`b`$ is comparable to $`a`$ if for some $`C\ge1`$ we have $`a_i/C\le |b_i|\le C a_i`$ for all sufficiently large $`i`$. Signs can vary. Put

```math
P_b(F)=\{(x,t)\in\mathbb R^2\mid t\ne0,\ x+t b_i\in F
\text{ for all sufficiently large }i\}.
```

**Theorem 1.** For $`0<\eta<1`$ there exists a compact $`K\subseteq[0,1]`$ of Lebesgue measure greater than $`1-\eta`$ with the following properties for every $`b`$ comparable to $`a`$.

1. The projection of $`P_b(K)`$ onto the scale axis has Lebesgue measure zero. The null set may depend on $`b`$.
2. If $`F`$ differs from $`K`$ by a Lebesgue null set, then $`P_b(F)`$ is purely one-unrectifiable. That is, for every Lipschitz $`\gamma:[0,1]\to\mathbb R^2`$,

```math
\mathcal H^1\big(P_b(F)\cap\gamma([0,1])\big)=0.
```

In particular, for **each** fixed nonzero scale the set of centers has length zero. The length statement on curves is simultaneous over all curves, which may be chosen after seeing $`K`$.

For an infinite bounded $`A`$, choose distinct $`z_i\in A`$ tending to $`z`$, with $`z_i\ne z`$, and take $`a_i=|z_i-z|`$. Every bi-Lipschitz map $`g:A\to\mathbb R`$ extends to $`z`$ by continuity. Set $`b_i=g(z_i)-g(z)`$. The shear $`(x,t)\mapsto(x+t g(z),t)`$ sends parameters giving $`x+t g(A)\subseteq F`$, $`t\ne0`$, into $`P_b(F)`$. The shear and its inverse are Lipschitz, so the same length conclusion holds for the original parameters. Unbounded patterns and their bi-Lipschitz images have no nonconstant copies in $`K`$.

The horizontal part has a quantitative form. In the next statement $`|\cdot|`$ denotes Lebesgue measure, or outer measure when necessary.

**Theorem 2.** Let $`L_n>0`$ be arbitrary and let $`0<\epsilon_n<1`$ tend to zero. We may choose $`K`$ in Theorem 1 together with successive nonempty finite index sets $`J_n`$ and lengths $`h_n\downarrow0`$ as follows. For every interval $`I`$ of length $`h_n`$ and every choice of real numbers $`v_i`$ with $`1/n\le|v_i|\le n`$ for $`i\in J_n`$,

```math
\left|\left\{x\in I\mid
\mathrm{dist}(x+a_i v_i,K)\le a_i L_n h_n
\text{ for all }i\in J_n\right\}\right|
\le\epsilon_n h_n .
\tag{1}
```

For example, $`L_n`$ can grow arbitrarily fast. The lengths $`h_n`$ are chosen after these bounds and may be very small. The estimate permits independent choices of the $`v_i`$, including both signs, and arbitrary errors in the indicated tubes.

## A finite construction for (1)

Fix an integer $`R\ge1`$, a deletion budget $`0<\delta<1`$, a length multiplier $`L>0`$ and a target fraction $`0<\epsilon<1`$. Write $`B=16R^2`$ and $`p=\delta/24`$. Choose $`m`$ so large that $`(1-p)^m\le\epsilon/8`$. Then take an integer $`S`$ with

```math
B^{m^2}S^m e^{-\epsilon S}<1/4 .
\tag{2}
```

We will use $`B^m`$ labels and divide the circle $`\mathbb T=\mathbb R/\mathbb Z`$ into $`S`$ half-open intervals of equal length, numbered from zero. For each label and each interval mark that pair independently with probability $`p`$.

### A single table for every list of translates

With probability greater than $`3/4`$, the table has this property. For any distinct labels $`c_1,\ldots,c_m`$ and any $`\theta_1,\ldots,\theta_m\in\mathbb T`$, the set of $`u\in\mathbb T`$ for which all the pairs

```math
\left(c_i,\lfloor S\{u+\theta_i\}\rfloor\right)
\quad(1\le i\le m)
```

are unmarked has measure at most $`\epsilon`$. Here braces denote fractional part.

Indeed, first fix the labels and residues $`r_1,\ldots,r_m`$ modulo $`S`$. Count the residues $`k`$ for which all $`(c_i,k+r_i)`$ are unmarked. The count is binomial with parameters $`S`$ and $`(1-p)^m`$, since different $`k`$ use disjoint table entries. With $`l=\lceil\epsilon S\rceil`$, the probability that the count reaches $`l`$ is at most

```math
\binom Sl(\epsilon/8)^l\le(e/8)^l\le e^{-\epsilon S}.
```

Sum this estimate over at most $`B^{m^2}S^m`$ choices and apply (2). Now write $`u=(k+w)/S`$ with $`0\le w<1`$. For each fixed $`w`$ use $`r_i=\lfloor w+S\theta_i\rfloor\bmod S`$ and average over $`k`$. Integrating in $`w`$ proves the assertion, with no discretization error in the translates.

### Separating the points

Pick $`m`$ terms $`q_1,\ldots,q_m`$ in sequence order from any prescribed tail of $`a`$, with

```math
q_1 L\le1/(2S),\qquad q_{j+1}\le q_j/(8R^2).
\tag{3}
```

Take any $`0<h\le q_m/(64R)`$. Choose independent uniform shifts $`\beta_j`$ on the circle, independently of the table. Label every real $`z`$ by the tuple

```math
C(z)_j=\left\lfloor B\left\{\frac{z}{4R q_j}+\beta_j\right\}\right\rfloor
\qquad(1\le j\le m).
```

For $`1/R\le |v_i|\le R`$, the labels of $`x_0+q_i v_i`$ are distinct for every $`x_0`$. If $`i<j`$, the absolute difference in the unwrapped phases at coordinate $`i`$ lies between $`7/(32R^2)`$ and $`9/32`$ by (3). Its circle distance exceeds $`1/B`$.

For each label $`c`$, let $`U_c`$ consist of all $`z`$ for which, in every coordinate $`j`$, the corresponding phase is at circle distance less than $`2h/(4R q_j)`$ from the closed interval $`[c_j/B,(c_j+1)/B]`$ modulo one. These sets are open. For each fixed $`z`$ the expected number of labels with $`z\in U_c`$ is at most

```math
\prod_{j=1}^m\left(1+\frac{16Rh}{q_j}\right)
\le\exp\left(\frac{32Rh}{q_m}\right)<2.
\tag{4}
```

This follows by independence of the shifts and $`\sum_j 1/q_j\le2/q_m`$. The bound includes points at cell boundaries.

### Deleting the marked intervals

For each marked pair $`(c,k)`$, delete the open set of $`z\in U_c`$ for which $`z/h`$ modulo one is within distance strictly less than $`1/S`$ of the closed interval $`[k/S,(k+1)/S]`$. Write $`D`$ for the union of these sets. At a fixed $`z`$ at most three such enlarged intervals on the circle can be relevant per label. By (4) and integration,

```math
\mathbb E|D\cap[0,1]|\le6p=\delta/4.
```

There is a choice with $`|D\cap[0,1]|<\delta`$ and the table property, by Markov's inequality and (2). Fix that choice.

Let $`x_0`$ be the left endpoint of any interval $`I`$ of length $`h`$ and put $`z_i=x_0+q_i v_i`$. Use the table property with $`c_i=C(z_i)`$, $`\theta_i=z_i/h\bmod1`$ and $`u=(x-x_0)/h`$. Except on a subset of $`I`$ of length at most $`\epsilon h`$, there is a marked pair for some $`x+q_i v_i`$. Every point within $`h/(2S)`$ of this number lies in $`D`$. Indeed it is within $`h+h/(2S)<2h`$ of $`z_i`$, and its fine phase moves by at most $`1/(2S)`$. Since $`q_i L h\le h/(2S)`$, this proves (1) at the given stage for any compact $`K`$ disjoint from $`D`$.

## Excluding vertical motion

We give the details to make the uniformity over comparable sequences explicit. Fix an integer $`R\ge1`$, a cost $`0<\delta<1`$, and $`\epsilon>0`$. Choose an integer $`d`$ with $`4/d<\delta/2`$. We will delete

```math
D'=\{z\in\mathbb R\mid \|Wz\|_{\mathbb T}<2/d\}
```

for some $`W>0`$, where $`\|\cdot\|_{\mathbb T}`$ denotes distance to the nearest integer. For $`W`$ large enough this costs less than $`\delta`$ in $`[0,1]`$, by counting complete periods and at most two incomplete periods.

For a positive integer $`m`$, choose $`m`$ terms $`q_1,\ldots,q_m`$ from the prescribed tail of $`a`$ with $`q_{j+1}\le \rho q_j`$, where $`0<\rho<1`$. Both $`m`$ and $`\rho`$ will be specified by the estimates. For any choice $`q_j/R\le|b_j'|\le R q_j`$, consider the phases $`W b_j' t`$ modulo one on $`[-R,R]`$.

Partition the circle into $`d`$ equal arcs. In each arc choose a translate of the same nonnegative Lipschitz bump $`g`$ supported in the interior, with positive integral $`c`$. For any of these translates, let $`f`$ be the translate minus $`c`$. Its periodic primitive $`G`$ is bounded. For $`i<j`$, integration by parts gives

```math
\begin{aligned}
\left|\int_{-R}^R f(W b_i' t) f(W b_j' t)\,dt\right|
&\le \frac{2\|G\|_\infty\|f\|_\infty}{W |b_i'|}
+2 R\|G\|_\infty\,\mathrm{Lip}(f)\frac{|b_j'|}{|b_i'|}
\\ &\le C_{R,d}\left(\frac1{Wq_m}+\rho\right).
\end{aligned}
```

Therefore

```math
\int_{-R}^R\left|\frac1m\sum_{j=1}^m f(W b_j' t)\right|^2dt
\le \frac{2R\|f\|_\infty^2}{m}
+C_{R,d}\left(\frac1{Wq_m}+\rho\right).
```

Choose $`m`$ large, then $`\rho`$ small, then the terms, then $`W`$ large enough that the right side is less than $`\epsilon c^2/d`$ and the cost bound holds. Missing the chosen arc forces the average to equal $`-c`$. Outside a set of $`t`$ of length less than $`\epsilon`$, the phases meet all $`d`$ arcs. For each such $`t`$ and every $`x`$, some phase lies within $`1/d`$ of $`-Wx`$ modulo one, so $`x+t b_j'\in D'`$ for some $`j`$. The same deletion works for all allowed choices of the $`b_j'`$. Only the exceptional set of $`t`$ depends on those choices.

## The compact set and the curve conclusion

At stage $`n\ge1`$ perform both constructions with $`R=n`$ and $`\delta=\eta 2^{-n-2}`$, using fresh tails each time. Use $`\epsilon_n,L_n`$ in the first construction and $`1/n`$ as the exceptional length in the second. Take $`J_n`$ to be the indices chosen in (3) and take $`h_n`$ smaller than half its predecessor when $`n>1`$. Removing all the open sets from $`[0,1]`$ gives the required compact $`K`$. The total deletion cost is at most $`\eta/2`$ and (1) holds at every stage.

For any fixed $`b`$ as in Theorem 1, from some stage on all the second construction's tests use allowed coefficients. Each $`t`$ in the scale projection of $`P_b(K)`$ belongs to the exceptional sets for **all sufficiently large** $`n`$, since $`|t|\le n`$ eventually and the copy contains every sufficiently late term. The lower limit of sets of length at most $`1/n`$ is null. This proves part 1.

Next fix a Lipschitz function $`T`$ on a subset of the real line, and let $`S`$ be the set of $`x`$ there with $`(x,T(x))\in P_b(K)`$. For this argument take $`L_n\ge n`$, as we may by increasing the prescribed bounds in the construction. It suffices to consider the part of $`S`$ on which $`1/M\le|T(x)|\le M`$ and all terms with $`i\ge M`$ belong to $`K`$, for one fixed integer $`M`$ at a time. Call this part $`S_M`$.

For a length-$`h_n`$ interval meeting $`S_M`$, choose $`x_*`$ in the intersection. Use $`v_i=b_i T(x_*)/a_i`$ in (1). For large $`n`$, $`1/n\le |v_i|\le n`$ and

```math
|b_i T(x)-a_i v_i|\le C a_i\,\mathrm{Lip}(T)h_n
\le a_i L_n h_n,\qquad x\in I\cap S_M,\quad i\in J_n.
```

Consequently $`|I\cap S_M|\le\epsilon_n h_n`$ on every such interval. Tiling bounded intervals and taking $`n\to\infty`$ proves $`|S_M|=0`$, also for outer measure. The graph map is Lipschitz, so its intersection with $`P_b(K)`$ has length zero.

Write $`\gamma(u)=(X(u),T(u))`$. Up to a set with image of length zero, a Lipschitz curve decomposes into countably many Lipschitz graphs over the two coordinate axes. Indeed, where $`X'`$ exists and is nonzero one can impose

```math
|X(v)-X(u)|\ge |v-u|/k
\quad\text{if }|v-u|<1/l
```

for some positive integers $`k,l`$. Subdivide the domain into intervals shorter than $`1/l`$ to obtain pieces with Lipschitz inverse in the $`X`$ coordinate. Use the same argument with $`T`$ wherever $`T'`$ is nonzero. The remaining image is null by almost-everywhere differentiability and the length formula for Lipschitz curves. Graphs over the scale axis are handled by part 1. This proves part 2 for $`K`$.

Finally suppose $`F\triangle K`$ is contained in a Borel null set $`N`$. For each $`i`$, the parameters $`u`$ at which $`X(u)+b_i T(u)\in N`$ and $`X'(u)+b_i T'(u)\ne0`$ form a null set by the same inverse argument. Discard their countable union and the exceptional curve points already discarded. At a remaining point with nonzero velocity, $`X'(u)+b_i T'(u)`$ is nonzero for every sufficiently large $`i`$, since $`b_i\to0`$ and eventually $`b_i\ne0`$. Thus eventual membership in $`F`$ implies eventual membership in $`K`$ there. This proves the assertion under null changes.

## Consequences for varying scales

Suppose on a set of centers $`S`$ one has $`x+a_i v_i(x)\in K`$ for all sufficiently large $`i`$ at each $`x\in S`$. Assume all $`v_i`$ have a common Lipschitz bound on $`S`$, and their absolute values eventually stay between two positive finite constants at each $`x`$. Then $`|S|=0`$. Use countably many uniform bounds and starting indices as above, with $`v_i(x_*)`$ in place of $`b_i T(x_*)/a_i`$. This allows unrelated displacements at different indices.

For some sequences we can also rule out Hölder choices on any positive-measure set of centers. Suppose $`a_i`$ is eventually decreasing, $`a_{i+1}/a_i\to0`$ and for every fixed positive integer $`m`$,

```math
\frac{\log(1/a_{i+m})}{\log(1/a_i)}\longrightarrow1 .
\tag{5}
```

This includes $`1/i!`$ and $`2^{-i^2}`$. In (3) use $`m`$ consecutive terms beginning sufficiently late and take $`h_n=q_m/(64n)`$. For each fixed stage $`n`$ the choices can be made so that, in addition to (3),

```math
n q_1 h_n^{1/n}\le h_n/(2S),
```

since (5) gives $`q_1/q_m^{1-1/n}\to0`$ as the starting index tends to infinity. Retain the stronger tolerance $`h_n/(2S)`$ from the finite construction. The preceding conclusion then holds whenever the functions have a common Hölder exponent $`\alpha>0`$ and common Hölder constant. For large $`n`$ the movement is bounded by $`n q_1 h_n^{1/n}`$. This last improvement has no bearing on the unrestricted existence of even one copy.

## Sources and scope

Erdős's Problem 4.33.7* on page 204 <https://users.renyi.hu/~p_erdos/1974-27.pdf#page=8> asks for avoidance of every nonconstant similarity of the prescribed infinite set. Kolountzakis, Theorem 2 <https://doi.org/10.1112/S0024609397003056> gives a null set of possible scales. The vertical argument above is a uniform version of that periodic idea. Kulkarni and Mora Cuéllar <https://arxiv.org/abs/2611.15734> bound exceptional parameters using Fourier decay and Hausdorff gauges. The horizontal estimate uses the separated phase labels of the earlier ratio-list argument <https://github.com/1337isnot1337/solved-conjectures/blob/e25188387aac103f3e3849fb528ff7205e7b08a0/research/erdos-similarity/RATIO-LISTS.md> with a new table of translated intervals. The two-summand theorem with independent dilations <https://hexagonmath.org/pdf/2612.05234v1#page=3> excludes whole grids. Here there is a single sequence.

OpenAI Codex developed this written argument for Cinna Davis's collection. No Lean verification is claimed.
