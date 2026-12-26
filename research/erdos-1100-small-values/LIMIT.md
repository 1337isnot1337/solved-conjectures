# The exponential rate for coprime consecutive divisors

**OpenAI Codex and Cinna Davis**

List all positive divisors of a squarefree integer $`n`$ in increasing order, starting at $`1`$. Count the neighboring pairs whose greatest common divisor is $`1`$. Write $`g(k)`$ for the largest possible count when $`n`$ has exactly $`k`$ prime factors. For instance, the list for $`30`$ is $`1,2,3,5,6,10,15,30`$. The first four pairs count.

Erdős asked how fast $`g(k)`$ grows and raised the possibility of determining it explicitly. See p. 173, (1.6) and the paragraph that follows, <https://users.renyi.hu/~p_erdos/1981-33.pdf#page=3>, and part (iii) of <https://www.erdosproblems.com/1100>.

**Theorem.** The following limit exists.

```math
L=\lim_{k\to\infty} g(k)^{1/k},
\qquad
\frac{1+\sqrt5}{2}\le L\le \frac{3}{2^{2/3}}.
```

The bounds on the base were known. The proof gives $`g(k)=L^{k+o(k)}`$ and a formula for $`L`$ in terms of finite lists of integers. It leaves the value of $`L`$ and a sharp order of growth open.

For positive integers $`a,b`$ with $`a+b\le k`$, prescribe $`a`$ prime factors for the smaller divisor and $`b`$ for the larger. The logarithm of the resulting maximum, divided by $`k`$, converges uniformly to a continuous function of the proportions. Some single layer, in which the two divisors have equally many prime factors, achieves the full exponential rate. In that layer the primes may all lie in a fixed relative interval at an exponential scale in $`k`$.

The difficulty in multiplying examples is that two neighboring subsets in the same copy of an order may share labels from the other copy. Instead we count groups of equal sums in which the **first and last** subsets are disjoint under one additive ordering. These counts multiply. The converse estimate below recovers a polynomial fraction of the adjacencies of *any* strict order as endpoints of such groups. This is what lets the product argument control the maximum over all orders.

## 1. From consecutive divisors to endpoints

For a weight list $`w`$ on $`[k]=\{1,\ldots,k\}`$, write $`w(S)=\sum_{i\in S}w_i`$. A strict order lists all subsets by increasing sum for positive real weights with distinct subset sums. Call consecutive subsets $`A,B`$ an edge if $`A\cap B=\varnothing`$, and put the lower sum first.

Erdős gave this formulation in the paper cited above. Taking $`w_i=\log p_i`$ for the distinct primes of $`n`$ gives a strict order by unique factorization. Coprimality is disjointness. Conversely, approximate any such weights by positive rationals preserving all the strict comparisons, and scale to positive integers $`a_i`$. By Bertrand's postulate choose a prime $`p_i`$ strictly between $`2^{(k+1)a_i}`$ and $`2^{(k+1)a_i+1}`$. The intervals are disjoint since the singleton sums differ. Each subset sum of the base-two logarithms differs from $`(k+1)a(S)`$ by a number in $`[0,k)`$. The old gaps are at least $`k+1`$ on this scale, so the entire order survives. Thus $`g(k)`$ is exactly the maximum edge count.

### A product of equal-sum groups

Choose positive integer weights $`u_i`$ and real weights $`v_i`$. For each attained primary sum $`t`$ the **fiber** at $`t`$ consists of the subsets $`S`$ with $`u(S)=t`$. Require that $`v(S)`$ be distinct inside each fiber. Count a fiber once if its $`v`$-minimum and $`v`$-maximum are disjoint. The zero fiber counts since both endpoints are empty. Write $`D(k)`$ for the maximum number of counted fibers and set $`D(0)=1`$. All such count maxima exist because the possible counts are bounded integers. We may always take $`v`$ integral by rational approximation within the finitely many strict comparisons and scaling.

For fixed $`k`$, finding $`D(k)`$ is a finite search in principle. There are finitely many weak orders of the primary sums and strict orders within the ties. Each choice imposes rational linear equalities and strict inequalities, including positivity of the primary weights. A feasible choice admits rational weights by density in the rational solution subspace, and rescaling clears denominators.

On two disjoint blocks of lengths $`r,s`$, multiply the second primary list by an integer greater than the first block's total primary weight. A combined sum determines both block sums by division with remainder. Each fiber is therefore the product of the two block fibers. Scale the secondary weights in the second block so that every nonzero difference within one of its fibers dominates all differences in the first block. The resulting order on each product is strict and both endpoints are unions of corresponding endpoints. In particular,

```math
D(r+s)\ge D(r)D(s).
```

We will prove, with $`R(k)=3k(1+\lfloor\log_2(k\cdot k!)\rfloor)`$, that

```math
D(k)\le g(k+1),\qquad g(k)\le R(k)D(k+1)
\qquad (k\ge1). \tag{1}
```

For the first inequality use weights $`u_i+\epsilon v_i`$ with $`\epsilon>0`$ and $`\epsilon\sum_i|v_i|\lt 1/8`$, and append a new label of weight $`1/2`$. All weights are positive. Each old fiber gives two consecutive copies centered at $`t`$ and $`t+1/2`$, each of radius less than $`1/8`$. Since the primary sums are integers the copies never interlace. The last member of the first copy and the first member of the second give an edge for every counted fiber.

### The converse by rounding at one gap scale

Fix a strict order. We can represent it by integers $`1\le w_i\le k!`$. Indeed, impose $`w(B)-w(A)\ge1`$ for every successive pair, including pairs that intersect. Scaling the original list makes this feasible. Summing from the empty set to each singleton gives $`w_i\ge1`$. Minimize the total weight. A feasible sublevel set is compact, so the minimizing face has an extreme point, which is also extreme in the feasible region. At that point $`k`$ independent constraints are tight, since otherwise a small displacement in either direction in their common nullspace preserves feasibility. Their matrix has entries in $`\{-1,0,1\}`$ and the right hand side consists of ones. Multiply the solution by the absolute determinant. Cramer's rule gives integers, and the determinant expansion bounds each by $`k!`$.

Start with any nonempty collection of edges in this order. All gaps are in $`[1,k\cdot k!]`$. Partition the edges according to the interval $`[h,2h)`$ containing their gap, where $`h=2^j`$ and $`0\le j\le\lfloor\log_2(k\cdot k!)\rfloor`$. Keep a largest class. Round the old weights by

```math
u_i=\left\lceil \frac{k w_i}{h}\right\rceil,
\qquad
0\le u(S)-\frac{k w(S)}h\lt k.
```

For each remaining edge $`A,B`$ the integer $`d=u(B)-u(A)`$ satisfies $`0\lt d\lt 3k`$. Keep a most frequent $`d`$. These two selections together retain at least the original count divided by $`R(k)`$.

Two subsets with the same rounded sum have old sums differing by strictly less than $`h`$. In particular,

```math
\begin{aligned}
u(C)=u(A)&\ \Longrightarrow\ w(C)\lt w(A)+h\le w(B),
\\ u(C)=u(B)&\ \Longrightarrow\ w(C)>w(B)-h\ge w(A).
\end{aligned}
```

Since $`A,B`$ were consecutive, $`A`$ is last in its rounded class in the old order, and $`B`$ is first in its class. This holds even when the original gap is exactly $`h`$.

Give the old labels secondary weights $`-w_i`$. Add one new label with primary weight $`d`$ and secondary weight $`-1-\sum_i w_i`$. Every subset using it precedes every subset omitting it in secondary order. Each class has the reversed old order. In the fiber at $`u(B)`$ the first class consists of the rounded class of $`A`$ with the new label added, and the second is the rounded class of $`B`$. Thus the endpoints are $`A`$ with the new label and $`B`$ alone. They are disjoint and recover the original edge, so different retained edges give different fibers. Starting with all the edges of a maximizing order proves (1).

### Existence of the limit

For fixed $`m\ge1`$, writing $`k=qm+r`$ with $`0\le r\lt m`$ gives $`D(k)\ge D(m)^q`$. As $`1\le D(k)\le 2^k`$, the roots $`D(k)^{1/k}`$ tend to their supremum. By (1), $`D(k-1)\le g(k)\le R(k)D(k+1)`$ for $`k\ge2`$. Since $`\log R(k)=O(\log k)`$, this proves

```math
L=\lim_{k\to\infty}g(k)^{1/k}
  =\sup_{m\ge1}D(m)^{1/m},
\qquad g(k)\le R(k)L^{k+1}.
```

For example, $`u=(1,1)`$ and $`v=(0,1)`$ count both the zero fiber and the fiber of sum one. Hence $`L\ge\sqrt2>1`$. Sections 2 and 4 give the stated bounds without using external estimates on $`g`$. From now on logarithms are natural.

## 2. The joint spectrum of the two sizes

Let $`a,b\ge1`$, $`a+b\le k`$, and $`c=k-a-b`$. Define $`G(k,a,b)`$ to be the maximum number of edges with $`|A|=a`$ and $`|B|=b`$, in that order. These are the numbers of prime factors of the smaller and larger divisors. Define $`D(k,a,b)`$ using counted fibers with minimum of size $`a`$ and maximum of size $`b`$. The product in Section 1 adds the triples $`(a,b,c)`$ and multiplies their counts. Negating the secondary list exchanges $`a,b`$ for $`D`$.

Write $`H(x)=-x\log x-(1-x)\log(1-x)`$ and $`H_3(x,y,z)=-x\log x-y\log y-z\log z`$, using $`0\log0=0`$.

**Theorem.** On the closed triangle $`x,y,z\ge0`$, $`x+y+z=1`$, there is a continuous concave function $`F`$, symmetric in $`x,y`$ and zero on the boundary, for which

```math
\log G(k,a,b)=kF(a/k,b/k,c/k)+o(k)
```

uniformly in the allowed sizes. The same formula holds for $`D(k,a,b)`$. At each point,

```math
H_3(x,y,z)-\max\{H(x),H(y)\}
\le F(x,y,z)\le \min\{H(x),H(y),H(z)\}. \tag{2}
```

For some $`0\lt s\lt 1/2`$ we have $`F(s,s,1-2s)=\max F=\log L`$. In particular, every sequence $`j/k\to s`$ of admissible sizes gives $`G(k,j,j)^{1/k}\to L`$.

### Comparing the counts with prescribed sizes

We choose all place multipliers and offsets used to form integer lists below to be integers. The two comparisons are

```math
\begin{aligned}
G(k,a,b)&\le R(k)D(k+2,a+1,b+1),
\\ D(k,a,b)&\le G(k+2,a+1,b+1).
\end{aligned} \tag{3}
```

For the first, apply the rounding argument just to the desired edges. Use two new labels of primary weights $`M+d,M`$ with $`M>\sum_i u_i+d`$. In the fiber at $`M+u(B)`$ exactly one new label occurs. Give these labels secondary weights $`-1-\sum_i w_i,0`$ respectively and the old labels weights $`-w_i`$. The classes with zero, one and two new labels occupy separate primary ranges. Within the one-label range the secondary offsets put the heavier label first and strictly separate the two classes. The endpoints are $`A`$ with the heavier label and $`B`$ with the lighter one, as required.

Conversely, use $`u_i-\epsilon v_i`$ with the same bound on $`\epsilon`$ as before, and append labels of weights $`M,M+1/2`$ where $`M`$ exceeds the total perturbed old weight by more than one. Again the one-label range is separate. Within it, each old fiber appears in two consecutive copies in *decreasing* secondary order. The boundary between them joins the old minimum with the first new label to the old maximum with the second. The minus sign ensures the required orientation.

Both extrema satisfy

```math
1\le G(k,a,b),\,D(k,a,b)\le
\min\left\{\binom{k}{a},\binom{k}{b},\binom{k}{c}\right\}. \tag{4}
```

For the lower bound choose disjoint $`A,B`$ of the desired sizes. The hyperplane $`u(A)=u(B)`$ meets the positive orthant. Any third subset $`C`$ imposes a proper extra equation to have that sum. Indeed no three distinct vertices of a cube are collinear, as a coordinate changing from zero to one on a line through two vertices permits only the two endpoint parameters at a vertex. Choose a positive rational point avoiding these finitely many proper subspaces and scale to integers. A secondary order putting $`A`$ first can be obtained by taking a generic list with $`v(A)\lt v(B)`$. The fiber consists of just those two sets. A sufficiently small positive perturbation by the secondary weights realizes their adjacency in a strict order as well.

For the upper bound the lower endpoints are distinct, and so are the upper endpoints. The unions are also distinct. In a counted fiber the union has primary sum twice the fiber value. For an edge with union $`U`$, restrict the order to the subsets of $`U`$. Complementation in $`U`$ reverses this order, so adjacent complements must form its unique middle pair. Counting the possible complements of the unions gives the third column of (4).

### A formula for the spectrum

Index the finite blocks by $`i`$. For a triple $`(a_i,b_i,c_i)`$ with $`a_i,b_i\ge1`$ and $`c_i\ge0`$, put $`m_i=a_i+b_i+c_i`$, $`p_i=(a_i,b_i,c_i)/m_i`$ and $`h_i=m_i^{-1}\log D(m_i,a_i,b_i)`$. At any interior point $`p`$ put

```math
F(p)=\sup\left\{\sum_i\lambda_i h_i:
\ \lambda_i\ge0,\quad \sum_i\lambda_i=1,\quad
\sum_i\lambda_i p_i=p\right\},
```

using finite lists of blocks and real coefficients. For sufficiently large $`m`$ the normalized triples $`(1,1,m-2)`$, $`(m-1,1,0)`$ and $`(1,m-1,0)`$ span a triangle containing $`p`$. Thus the set is nonempty. Mixing lists gives concavity. Reversing secondary orders gives symmetry. By (4), $`\binom{k}{a}\le\exp(kH(a/k))`$ and concavity of $`H`$,

```math
0\le F(x,y,z)\le\min\{H(x),H(y),H(z)\}.
```

A finite concave function is continuous in the relative interior of its domain. The bound gives a continuous extension by zero on every face. Concavity persists by taking limits.

Consider any sequence with $`k\to\infty`$ and $`(a,b,c)/k\to p`$. At the boundary, (4) squeezes both normalized logarithms to zero. In the interior the one-block list bounds $`k^{-1}\log D(k,a,b)`$ from above by $`F((a,b,c)/k)`$ for all large $`k`$.

For the lower limit, fix any mixture at $`p=(x,y,z)`$ and $`0\lt\delta\lt1`$. Use $`\lfloor(1-\delta)k\lambda_i/m_i\rfloor`$ copies of each block of size $`m_i`$. Their total triple is coordinatewise at most $`(1-\delta)kp`$. Each remaining coordinate is at least $`\delta k\min\{x,y,z\}-o(k)`$. All are eventually positive, so the remainder supplies a block with at least one counted fiber. Multiplication of counts gives

```math
\liminf_{k\to\infty} \frac{\log D(k,a,b)}k
\ge (1-\delta)\sum_i\lambda_i h_i.
```

Let $`\delta`$ decrease to zero and take the supremum over mixtures. This proves convergence for $`D`$. For interior $`p`$, use (3) at $`(k,a,b)`$ and $`(k-2,a-1,b-1)`$. Both reduced sizes are eventually positive, the limiting proportions are unchanged, and $`\log R(k)=o(k)`$. This proves the same limit for $`G`$. A failure of uniformity would give a sequence with error bounded away from zero after normalization. By compactness a subsequence of its proportions converges, contradicting what we just proved.

### A lower bound throughout the triangle

There are $`k!/(a!b!c!)`$ ordered disjoint pairs of the prescribed sizes. Put $`N=\max\{\binom{k}{a},\binom{k}{b}\}`$ and $`M=4N`$. Give each label an independent uniform integer weight in $`[1,M]`$. For a fixed $`A`$, a rival of the same size ties its sum with probability at most $`1/M`$, by conditioning on all weights except one on which the two indicators differ. A union bound over rivals of $`A`$ and of $`B`$ gives failure probability at most $`(2N-2)/M\lt1/2`$. By averaging, some assignment makes both endpoint sums unique within their own sizes for at least half of the pairs.

Add $`kM+1`$ to every weight to separate sizes, and denote the new list by $`w`$. The endpoint sums are now globally unique. The signed differences $`w(B)-w(A)`$ have at most $`2kM+1`$ possible values, since the added offset contributes the same $`(b-a)(kM+1)`$ to all of them. A most frequent difference $`d`$ is nonzero by uniqueness. Add two primary weights $`T+d,T`$ with $`T>\sum_i w_i+2|d|+1`$. Each retained value $`T+w(B)`$ has exactly two representations, $`A`$ with the first new label and $`B`$ with the second. Uniqueness and fixed difference make the values distinct. Giving the first new label a lower secondary weight than the second, with all old secondary weights initially zero, and perturbing generically by a sufficiently small amount, puts all the pairs in the desired order. Thus

```math
D(k+2,a+1,b+1)\ge \frac{k!}{2a!b!c!(2kM+1)}.
```

Along sequences tending to an interior point, Stirling's formula gives $`H_3(x,y,z)`$ from the multinomial count and subtracts $`\max\{H(x),H(y)\}`$ from the loss. The convergence already proved, followed by continuity at the boundary, gives the lower bound in (2).

### A maximizing layer

Only the first edge has an empty endpoint. For $`k\ge2`$, if $`G_*`$ is the largest $`G(k,a,b)`$, then $`G_*\le g(k)\le 1+k^2G_*`$. Uniformity and approximation of interior points by integer triples give $`\log L=\max F`$. One coordinate is at most $`1/3`$, so (2) gives $`L\le\exp(H(1/3))=3/2^{2/3}`$.

The maximum is positive, hence attained in the interior. By symmetry and concavity the midpoint of a maximizer and its reflection interchanging $`x,y`$ also maximizes $`F`$. This proves the assertion about $`s`$. On the diagonal the explicit lower bound in (2) reduces to $`(1-x)H(x/(1-x))`$. We do not know whether its maximizer also maximizes $`F`$ or whether the maximizing $`s`$ is unique.

## 3. Unique representations and one common difference

For positive integer weights on $`m`$ labels and one positive integer $`d`$, count ordered pairs of disjoint subsets $`A,B`$ with $`w(B)-w(A)=d`$ such that each endpoint sum has exactly one representation among **all** subsets. Other sums may have ties. Let $`E(m)`$ maximize this count over the weights and $`d`$. Let $`P(m)`$ maximize the number of sums with exactly two representations, disjoint from each other, over positive integer weights.

We claim that

```math
L=\sup_{m\ge1}E(m)^{1/m}
 =\lim_{m\to\infty}E(m)^{1/m}
 =\lim_{m\to\infty}P(m)^{1/m}.
```

The product of two lists with place multiplier $`R`$ larger than the first total gives common difference $`d_1+Rd_2`$. The two block sums are recoverable, so uniqueness is preserved. Hence $`E`$ is supermultiplicative. Binary powers give $`E(m)\ge1`$ for $`m\ge1`$, and the same division argument as for $`D`$ gives a limit equal to the supremum. Omit the remainder block when the remainder is zero. Moreover,

```math
E(m)\le P(m+1),\qquad P(m)\le D(m).
```

Indeed, appending a label of weight $`d`$ gives exactly two representations of each selected upper sum, namely $`B`$ and $`A`$ with the new label. All the upper sums are distinct by uniqueness and the fixed difference. Any strict secondary order counts a fiber with just two disjoint representations. It remains to bound the rate of $`E`$ from below.

Take a maximizing block for $`D(m)`$ with integer secondary weights $`v_i`$, and put $`V=\sum_i|v_i|`$. Make $`r`$ copies. Use base $`R>\sum_i u_i`$ to encode the primary values as digits of an integer $`W`$. In copy $`\nu`$, $`0\le\nu\lt r`$, give label $`i`$ the positive integer weight

```math
H_0 R^\nu u_i+v_i,\qquad H_0>2rV+1
```

with $`H_0`$ integral. The sum determines $`W`$ and the total secondary cost, since the latter is in $`[-rV,rV]`$.

Choose a word of $`r`$ counted fibers. The union of the minima is the unique minimizer of total secondary cost for that word, since each departure strictly increases at least one cost and decreases none. The same holds for the maxima with the inequality reversed. Thus these disjoint unions have unique sums even if there are other ties. Different words have different primary digits. The difference of the two sums is an integer from $`0`$ to $`2rV`$. Only the all-zero word gives zero, because coincident disjoint extrema must both be empty. If there are nonzero words, retain a most frequent positive difference. This gives the following inequality, whose right side is zero when there are no nonzero words.

```math
E(rm)\ge \frac{D(m)^r-1}{1+2rV}.
```

Take $`r`$ to infinity with $`m`$ fixed. If $`D(m)>1`$, the rate of $`E`$ is at least $`D(m)^{1/m}`$, and for $`D(m)=1`$ this is automatic. Taking the supremum proves the claim for $`E`$, and $`E(m-1)\le P(m)\le D(m)`$ proves it for $`P`$.

The same argument allows two different additive costs for choosing the endpoints. Minimize each cost separately, assuming each is strict in every fiber, and count fibers with disjoint selections. If the count is $`C`$, then $`C\le L^m`$. To see this, scale both costs to integers after rational approximation and repeat the block as above. Encode, in decreasing order of significance, the primary digits, the first total cost and the second total cost. Choose the multiplier for the first cost larger than the full range of the second, then choose the primary multiplier larger than the full range of the combined costs. Each selected sum is unique by its own minimizing property. Except for the all-zero word, the second selection has strictly larger first cost, hence larger encoded sum. The two cost differences have $`O(r^2)`$ joint values for fixed lists. If $`C=1`$, use $`L\ge1`$. Otherwise select a most frequent pair of differences among the nonzero words and take roots as above.

## 4. A formula using all disjoint representations

Fix a list $`u`$ of $`m\ge1`$ positive integers, allowing repetitions, and any integer shift $`d`$, including zero. Put

```math
\begin{aligned}
r(t)&=\#\{A:u(A)=t\},
\\ e_d(t)&=\#\{(A,B): A\cap B=\varnothing,\ u(A)=t,\ u(B)=t+d\},
\\ Q(u,d)&=\sum_{t:\ e_d(t)>0}\frac{e_d(t)}{\sqrt{r(t)r(t+d)}} .
\end{aligned}
```

These counts can be read from the coefficients of $`\prod_i(1+X^{u_i})`$ and $`\prod_i(1+X^{u_i}+Y^{u_i})`$, respectively. Then

```math
\boxed{\displaystyle L=\sup_{m,u,d} Q(u,d)^{1/m}.} \tag{5}
```

In particular, $`L>\varphi=(1+\sqrt5)/2`$ holds exactly when a single finite list and shift satisfy $`Q(u,d)>\varphi^m`$. Every pair counted for $`E(m)`$ contributes one at its own lower sum, giving the inequality $`L\le\sup Q(u,d)^{1/m}`$.

### Balancing the multiplicities

For the reverse inequality fix $`m,u,d`$ and abbreviate $`Q=Q(u,d)`$. It suffices to handle $`Q>1`$. On the alphabet of $`s`$ indices with $`e_d(t)>0`$ assign the weight $`q_t=e_d(t)/\sqrt{r(t)r(t+d)}`$. The total product weight of all length-$`n`$ words is $`Q^n`$. Group them by the number of occurrences of each letter. There are at most $`(n+1)^s`$ groups, so one group $`\mathcal W`$ satisfies

```math
\frac{|\mathcal W|K}{\sqrt J}\ge\frac{Q^n}{(n+1)^s},
\qquad
K=\prod_{\nu=1}^n e_d(w_\nu),\quad
J=\prod_{\nu=1}^n r(w_\nu)r(w_\nu+d).
```

Here $`w`$ is any word in $`\mathcal W`$. Both products depend only on the letter counts.

Use $`2n`$ copies of $`u`$, multiplying their weights by $`1,R,\ldots,R^{2n-1}`$ with integer $`R>\sum_i u_i`$. For each $`w,w'\in\mathcal W`$ choose any ordered disjoint pair at each letter of $`w`$ in the first half. Independently choose an ordered disjoint pair at each letter of $`w'`$ and reverse its two sides in the second half. There are $`N=|\mathcal W|^2K^2`$ distinct ordered pairs globally, since the two subsets recover every local pair and both words even for $`d=0`$. Their signed differences are all

```math
d\left(\sum_{\nu=0}^{n-1}R^\nu-\sum_{\nu=n}^{2n-1}R^\nu\right).
```

Each first sum has exactly $`\prod_\nu r(w_\nu)\prod_\nu r(w'_\nu+d)=J`$ representations. Indeed, the digits are determined without carries, and the words have the same letter counts. The second sum has exactly $`J`$ representations as well. Reversal is what balances the two multiplicities.

### Making both sums unique

Assign an independent uniform integer in $`[1,4J]`$ to each of the $`2nm`$ labels. For any rival representation of an endpoint, equality of the added sums fixes at most one possible value of any one differing coordinate once the others are fixed. Each pair therefore keeps both endpoints unique in the two coordinates with probability at least $`1-2(J-1)/(4J)>1/2`$. Some assignment keeps at least $`N/2`$ pairs. Multiply each primary weight by $`8nmJ+1`$ and add its assigned integer. This encodes both coordinates, as even the largest added subset sum is at most $`8nmJ`$. The surviving endpoint sums are globally unique.

At most $`16nmJ+1`$ signed differences remain possible. Equal encoded sums for a surviving pair force the same subset on both sides, hence the empty pair by disjointness. Discard this one pair if present. Since $`N/J\ge Q^{2n}/(n+1)^{2s}`$ and $`Q>1`$, at least $`N/4`$ pairs remain for all sufficiently large $`n`$. Keep a most frequent difference and swap the two sides throughout if necessary to make it positive. We obtain

```math
E(2nm)\ge \frac{N}{4(16nmJ+1)}
\ge \frac{Q^{2n}}{4(16nm+1)(n+1)^{2s}}.
```

Taking $`(2nm)`$-th roots with the original list and shift fixed gives $`L\ge Q^{1/m}`$, completing (5).

For $`m`$ unit weights and $`d=0`$, the size-$`j`$ contribution is $`\binom mj\binom{m-j}j/\binom mj`$. Hence

```math
Q(u,0)=\sum_{0\le j\le m/2}\binom{m-j}{j}
       =\mathrm{Fib}_{m+1}.
```

The sum counts tilings of a row of length $`m`$ by unit squares and dominoes, grouped by the number of dominoes. Considering the last tile gives the Fibonacci recurrence with initial counts $`1,1`$. Here $`\mathrm{Fib}_0=0`$, $`\mathrm{Fib}_1=1`$. The roots tend to $`\varphi`$, proving the lower bound on $`L`$.

## 5. Locating the primes

Let $`G_{X,\eta}(k,j,j)`$ denote the maximum defining $`G(k,j,j)`$ when all $`k`$ primes must lie in $`[X,(1+\eta)X]`$, with $`\eta>0`$. We use this notation when the interval contains at least $`k`$ primes.

For **fixed** $`k,j,\eta`$ with $`1\le j\le k/2`$, we have exact equality $`G_{X,\eta}(k,j,j)=G(k,j,j)`$ for all sufficiently large $`X`$. Take a maximizing strict order and restrict to size $`j`$. All its counted edges remain consecutive. Rescale the individual weights into $`(0,\log(1+\eta))`$. Around them choose disjoint open intervals so small that all size-$`j`$ comparisons are preserved for every choice in the intervals. By the prime number theorem each interval $`(\alpha,\beta)`$ contains a value $`\log(p/X)`$ for large $`X`$, since $`(Xe^\alpha,Xe^\beta)`$ has fixed relative width. The shift by $`\log X`$ preserves within-layer comparisons. Once $`\log X>k\log(1+\eta)`$, different sizes occupy separate ranges, so all the chosen edges survive. This gives no uniform threshold in $`k`$.

**Theorem.** Fix $`\eta>0`$. Suppose $`1\le j=j(k)\le k/2`$, $`j/k\to s\in(0,1/2)`$, and $`X=X(k)>0`$ satisfies

```math
\liminf_{k\to\infty}\frac{\log X}{k}>\frac{40}{19}H(s).
```

Then for all sufficiently large $`k`$ the restricted maximum is defined, and

```math
\lim_{k\to\infty}\frac{\log G_{X,\eta}(k,j,j)}k=F(s,s,1-2s).
```

In particular, $`X=2^{(40/19+\epsilon)k}`$ works for every fixed $`\epsilon>0`$, since $`H(s)\le\log 2`$. For this choice of $`X`$, at a maximizing $`s`$ we get squarefree products with $`\log n=k\log X+O_\eta(k)=\Theta(k^2)`$ attaining the full exponential rate. The assertion for varying $`k`$ concerns the rate. We do not assert exact finite equality at this scale.

### Obtaining unique endpoints of the prescribed size

Let $`E(m,i,i)`$ impose size $`i`$ on both endpoints in Section 3. Whenever $`i/m\to s\in(0,1/2)`$,

```math
\liminf_{m\to\infty}\frac{\log E(m,i,i)}m\ge F(s,s,1-2s).
```

To prove this, first fix $`0\lt\delta\lt1`$ and a height error $`\epsilon>0`$. Choose a large fixed block of length $`h`$ and equal sizes $`\ell`$ with $`\ell/h`$ as close to $`s`$ as needed and $`h^{-1}\log D(h,\ell,\ell)\ge F(s,s,1-2s)-\epsilon`$, using Section 2. Set $`r=\lfloor(1-\delta)m/h\rfloor`$. Repetition as in Section 3 with the chosen integer secondary list gives

```math
E(rh,r\ell,r\ell)\ge \frac{D(h,\ell,\ell)^r}{1+2r\sum_i |v_i|}.
```

Every chosen fiber has nonempty disjoint endpoints, so no word has zero difference. The remaining block has length $`m-rh`$ tending to infinity and size fraction

```math
\frac{i-r\ell}{m-rh}\longrightarrow
s+\frac{1-\delta}{\delta}(s-\ell/h).
```

Choose the approximation to $`s`$ after fixing $`\delta`$ so the last quantity is strictly between zero and $`1/2`$. Binary powers on the remaining labels give a pair of the required size by taking two disjoint sets and ordering them by their sums. The product for $`E`$ adds the sizes. Taking the lower limit for fixed block and then letting the errors tend to zero proves the estimate.

### Isolating many ties in a bounded interval

Put $`m=k-2`$, $`i=j-1`$, so $`i/m\to s`$. Take an integer list $`w`$ realizing $`E(m,i,i)`$ with common difference $`d`$. Write $`B_0=\binom mi`$ and $`\rho=1/(16B_0)`$. For uniform $`\theta\in[0,1]`$ set $`z_l=\{\theta w_l\}`$, the fractional part. If $`A`$ is a selected endpoint and $`C`$ a different $`i`$-set, then $`z(A)-z(C)`$ modulo one is uniform, since $`w(A)-w(C)`$ is a nonzero integer. Its distance from the nearest integer is less than $`\rho`$ with probability $`2\rho`$. A union bound over the rivals of both endpoints costs at most $`4\rho(B_0-1)\lt1/4`$ per pair.

Thus some $`\theta`$ leaves at least half the pairs with each endpoint separated by at least $`\rho`$ from every rival in its layer, even modulo one. For every such pair $`A,B`$ the real difference $`z(B)-z(A)`$ is in $`(-m,m)`$ and congruent to $`\theta d`$ modulo one. At most $`2m+1`$ real differences occur. Keep a most frequent one, $`b`$.

Append two weights $`M+b,M`$ with $`M=4k`$. Each retained pair gives a tie of two $`j`$-sets,

```math
z(A)+M+b=z(B)+M.
```

Every third $`j`$-set lies at least $`\rho`$ away. A set with one new label is separated by comparison with the endpoint using that label. A set with neither has sum below $`m`$, and one with both has sum above $`2M-m>M+m`$. The tied sums lie in $`[M,M+m)`$ and are distinct for distinct pairs by separation of the old upper endpoints. No bound on the original integers $`w_l`$ was needed.

### Replacing the weights by logarithms of primes

Use the possibly narrower logarithmic width $`A_0=\min\{\log(1+\eta),H(s)\}>0`$. For the $`k`$ weights $`x_l`$ just constructed put

```math
\lambda=\frac{A_0}{20k},\qquad
y_l=\log X+\frac{A_0}{4}+\lambda x_l,\qquad
\tau=\frac{\lambda\rho}{10k}.
```

All $`x_l`$ lie in $`[0,5k)`$. Thus the targets are between $`\log X+A_0/4`$ and $`\log X+A_0/2`$, and every tie is separated from third sets in its layer by at least $`\lambda\rho`$. Stirling's formula and the strict hypothesis on $`X`$ give

```math
\log(1/\tau)=kH(s)+o(k),\qquad
X^{-19/40}=o(\tau/k).
```

Baker, Harman and Pintz, *The difference between consecutive primes, II*, Theorem 1, p. 532, <https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=1>, give a prime in $`[x-x^{0.525},x]`$ for all sufficiently large $`x`$. At $`x=e^u\ge X`$ this puts a prime logarithm in $`[u-2X^{-19/40},u]`$, using $`-\log(1-t)\le2t`$ for small positive $`t`$.

Inside each $`[y_l-\tau,y_l+\tau]`$ fit $`k`$ disjoint closed intervals of length $`\tau/k`$ with gaps. All lie inside $`[\log X,\log X+A_0]`$. Apply the Baker–Harman–Pintz theorem at the exponential of each right endpoint. For large $`k`$ this gives at least $`k`$ distinct choices in each neighborhood. A greedy choice therefore supplies distinct primes even when neighborhoods overlap.

Unique factorization breaks every tie. The error in comparing any two size-$`j`$ sums is at most $`2k\tau\lt\lambda\rho`$, so no third set can come between the two formerly tied sets. Either orientation counts. Different sizes are separated since $`\log X>kA_0`$ eventually. Consequently

```math
\frac{E(k-2,j-1,j-1)}{2(2m+1)}
\le G_{X,\eta}(k,j,j)\le G(k,j,j).
```

The lower limit proved above and the joint spectrum give the theorem.

## 6. Sources and scope

**The growth question.** Paul Erdős, *Some problems and results on additive and multiplicative number theory* (1981), pp. 171 and 173, defines the divisor list, credits joint bounds with Simonovits, and gives the strict subset-sum formulation. See <https://users.renyi.hu/~p_erdos/1981-33.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1981-33.pdf#page=3>. The modern Formal Conjectures statement interprets the request as a sharp order up to constant factors, <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1100.lean#L103-L120>. Convergence of the roots still allows subexponential factors. We have no proof of $`g(k)=\Theta(L^k)`$. Maximizing over integers bounded by a given size is a different question.

**Upper bound.** Paul Erdős and Gérald Tenenbaum, *Sur les fonctions arithmétiques liées aux diviseurs consécutifs* (1989), Théorème 1, p. 287, implies the upper base above in the squarefree case. The proof credits an unpublished argument of Erdős and Simonovits. See <https://users.renyi.hu/~p_erdos/1989-37.pdf#page=3> and <https://users.renyi.hu/~p_erdos/1989-37.pdf#page=7>.

**Fibonacci counts.** Ilya Chevyrev, Dominic Searles and Arkadii Slinko, *On the Number of Facets of Polytopes Representing Comparative Probability Orders*, Definitions 4–5 and Theorem 3(a), give a representable order with $`\mathrm{Fib}_{k+1}`$ flippable pairs. See <https://arxiv.org/pdf/1103.3938#page=4> and <https://arxiv.org/pdf/1103.3938#page=6>. Each is a disjoint adjacency, called a critical pair there. Flippability additionally requires adjacency after adjoining any common set disjoint from both sides. Thus the construction gives a lower bound here, while upper bounds for flippable pairs alone do not apply. The account at <https://erdosproblems.ai/wiki/problems/divisors/E1100/claims/2026_08_04_ross> credits Samuel Korsky with pointing out this application in July 2026.

Yi Yu's two December 2026 notes both state in Theorem 1 that $`g(k)\ge 2\mathrm{Fib}_k+k-3`$ for $`k\ge3`$. The first linked note reports a construction with exactly that count for every $`k\ge3`$, and the second states exact attainment for $`k\ge4`$ with a separate lower bound at three. Exact attainment describes a witness. It does not bound the maximum from above. This improves the leading constant of a Fibonacci lower bound with the same exponential base. See <https://zenodo.org/records/24730631/files/ext_erdosproblems_1100_iii_sc_ext1.pdf#page=1> and <https://zenodo.org/records/24730671/files/ext_erdosproblems_1100_iii_sc_ext2.pdf#page=1>.

**Layers, prime intervals and the limit notation.** Michael M. Ross's June 2026 reduction already writes $`\gamma=\lim_k g_{\mathrm{sf}}(k)^{1/k}`$ in its abstract and Remark 1. Theorem 1 treats complementary splits of a fixed list, Proposition 1 separates layers, and Theorem 2 gives a conditional lower bound. The upper and lower estimates there constrain the two limiting extremes separately. They leave open whether they agree. See <https://zenodo.org/records/20769000/files/A_Reduction_of_the_Squarefree_Coprime_Adjacent_Divisor_Problem.pdf#page=1>, <https://zenodo.org/records/20769000/files/A_Reduction_of_the_Squarefree_Coprime_Adjacent_Divisor_Problem.pdf#page=3> and <https://zenodo.org/records/20769000/files/A_Reduction_of_the_Squarefree_Coprime_Adjacent_Divisor_Problem.pdf#page=5>.

Ross's August paper, Theorem 1.1, states $`g(k)\gg\varphi^k/\sqrt{k}`$ and $`\liminf_{k\to\infty}g(k)^{1/k}\ge\varphi`$. His Theorems 3.1 and 5.1 use a prime interval and a within-layer estimate, and Section 6 takes a single layer. See <https://zenodo.org/records/21790847/files/An_Unconditional_Golden_Ratio_Lower_Bound.pdf#page=2> and Remark 7.2 at <https://zenodo.org/records/21790847/files/An_Unconditional_Golden_Ratio_Lower_Bound.pdf#page=10>. See also his fixed-size transfer at <https://zenodo.org/records/20805068/files/From_Tight_Band_Weights_to_Primes.pdf#page=3> and his stated concentration result in the prime-block ensemble at <https://zenodo.org/records/21000026/files/Concentration_of_Within_Layer_Adjacencies.pdf#page=5>. The comparison (1) proves convergence across all sizes. Sections 2 and 5 retain the optimum exponential rate in a single layer even if that rate exceeds $`\varphi`$. These are statements about maxima. They give no frequency estimate for random prime choices.

**Block constructions.** farilyaz distinguished disjoint representatives from disjoint additive endpoints in repeated blocks and computed the growth rate for particular residue constructions. See <https://github.com/1337isnot1337/solved-conjectures/pull/1324>, <https://github.com/1337isnot1337/solved-conjectures/blob/db6636a640fccccd57bf7f3b1f0194dd574d9792/research/erdos-1100-small-values/CARRY-GROUPS.md#L1-L14> and <https://github.com/1337isnot1337/solved-conjectures/blob/db6636a640fccccd57bf7f3b1f0194dd574d9792/research/erdos-1100-small-values/GROWTH.md#L81-L87>. The rounding step in Section 1 passes from an arbitrary strict order to additive endpoints. The finite maxima through seven primes in that work and the eight-prime calculation by ahrazzle at <https://github.com/1337isnot1337/solved-conjectures/pull/2582> address individual sizes.

OpenAI Codex developed the arguments and wrote this note for Cinna Davis's project. The bounds from the literature are included for context. The only short-interval input used in the proof is the theorem of Baker, Harman and Pintz cited in Section 5, <https://doi.org/10.1112/plms/83.3.532>.
