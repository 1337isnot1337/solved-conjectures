# The upper exponent for dense iterated sumsets tends to zero

For a nonempty finite set $A$ in an abelian group write $hA$ for all sums of exactly $h$ members of $A$, allowing repetitions. Put $`0A=\{0\}`$. For a finite abelian group $G$ of order $n$, let $f_k(G)$ be the largest integer $f$ for which every $S\subseteq G$ with $|S|\ge n-f$ is $kA$ for some $A\subseteq G$. The empty set is allowed as a root. We take $n\ge3$ and $k\ge2$. For the bounds below the existence of a nonrepresentable set follows directly from the proof.

**Theorem.** Let $b,L\ge2$ be integers and $k\ge b^L$. Set $\lambda=(1-1/b)^2$. In every finite abelian group of sufficiently large order $n$ there is a set missing at most

```math
 O\!\left(k^2 n^{1/L+1-\lambda}\log(2n)\right)
```

points which is not $kA$ for any $A$, provided $1/L+1-\lambda\lt1$. Here sufficiently large can depend on $k$. In particular, uniformly in the group, the exponent in the upper bound on $f_k(G)$ tends to zero. Quantitatively,

```math
 \limsup_{n\to\infty}
 \ \max_{\substack{G\ \mathrm{abelian}\\ |G|=n}}
 \frac{\log(1+f_k(G))}{\log n}
 \le (1+o(1))\frac{\log\log k}{\log k}
 \qquad (k\to\infty).
```

This proves the prediction immediately before [Chae and Lee, Conjecture 5.1, p. 20](https://arxiv.org/pdf/2610.08629v2#page=20). We do not require multiplication by $k$ to be invertible. The result does not specify the optimal exponent at fixed $k$.

## 1. Comparing two orders

For $1\le p\le k$ one has the usual sumset projection inequality

```math
 |pA|\ge |kA|^{p/k}. \tag{1}
```

For completeness, order $A$ and choose the lexicographically first representing tuple of each element of $kA$. Its restriction to any $p$ positions, in their original order, is the lexicographically first tuple for the corresponding subsum. Replacing it by an earlier tuple of the same sum would contradict the original choice, by commutativity.

Let $X=(X_1,\ldots,X_k)$ be uniform on the chosen tuples. Write $H$ for Shannon entropy. For a set $I$ of $p$ positions the projected support has size at most $|pA|$, so

```math
 \log |pA|\ge H(X_I)
 \ge \sum_{i\in I}H(X_i\mid X_1,\ldots,X_{i-1}).
```

The second inequality is the chain rule followed by conditioning on all earlier positions. Average over $I$. Each position appears with probability $p/k$, and the sum of the conditional entropies is $\log|kA|$. This proves (1).

## 2. Selecting few summands

**Lemma.** Under the same parameter conditions $b,L\ge2$, $k\ge b^L$, put $N=|kA|$. There is $B\subseteq A$ with

```math
 |B|\le k\lceil4kN^{1/L}\rceil,\qquad
 |kB|\ge \tfrac34 N^\lambda . \tag{2}
```

This part allows any abelian ambient group. There is no density assumption on $kA$.

**Proof.** Put $m=\lceil4kN^{1/L}\rceil$. Start with $`Y_0=\{0\}`$. For $h=0,\ldots,b^{L-1}-1$, form $Y_{h+1}$ by taking the union of $m$ translates $Y_h+a$ with $a\in A$. At each of the $m$ choices take a translate adding as many new points to that union as possible. A choice adding zero points may repeat a previous choice. For every $a\in A$,

```math
 |(Y_h+a)\setminus Y_{h+1}|\le |Y_{h+1}|/m. \tag{3}
```

Indeed, at every choice the newly added count is at least the final uncovered count of that translate. Add the $m$ inequalities. The sizes $|Y_h|$ are nondecreasing, and each is at most $N$ since $Y_h\subseteq hA$ and a fixed translate of $hA$ lies in $kA$.

Consider consecutive entries $i,j$ in the list

```math
 0,\ 1,\ b,\ b^2,\ \ldots,\ b^{L-1}.
```

There are $L$ ratios $|Y_j|/|Y_i|$. Their product is at most $N$. Fix a pair for which the ratio is at most $N^{1/L}$. We have $i/j\le 1/b$ and $j\le k/b$.

Put $d=j-i$. Fix **any** ordered list $a_1,\ldots,a_d$ from $A$. For a uniformly random $y\in Y_i$, we claim

```math
 \Pr[y+a_1+\cdots+a_d\in Y_j]\ge 1-\frac{d}{4k}. \tag{4}
```

To see this, follow the successive partial sums starting from $y$. At step $z$ a first exit from the prescribed sets must end in

```math
 (Y_{i+z-1}+a_z)\setminus Y_{i+z}.
```

The map from the initial point to this partial sum is injective, being a fixed translation. So at most $|Y_{i+z}|/m\le |Y_j|/m$ initial points have this first exit, by (3). Sum over $z$ and divide by $|Y_i|$. This proves (4) since $|Y_j|/|Y_i|\le N^{1/L}$. No uniformity of the intermediate partial sums is being presumed.

Take $\ell=\lfloor k/j\rfloor$, $p=\ell d$. We have

```math
 p=\ell j(1-i/j)\ge k(1-j/k)(1-i/j)\ge \lambda k .
```

For each $x\in pA$, fix one representation and split it into $\ell$ blocks of $d$ summands. Draw $\ell$ independent uniform offsets $y_1,\ldots,y_\ell$ from $Y_i$. Applying (4) to each block and taking a union bound gives

```math
 \Pr[x+y_1+\cdots+y_\ell\in\ell Y_j]\ge 1-\frac{p}{4k}\ge \frac34 .
```

The distribution of the offsets is the same for every $x$. Average the number of successful $x$ over one common draw of the offsets. For some draw at least $3|pA|/4$ points succeed. Translation by the sum of those offsets preserves distinctness. Thus $|\ell Y_j|\ge3|pA|/4$.

Take $B$ to consist of all translation increments used to form $Y_1,\ldots,Y_j$. Then $|B|\le jm$, $Y_j\subseteq jB$ and a fixed translate of $\ell Y_j$ lies in $kB$, by padding with $k-\ell j$ copies of any one element of $B$. Thus (1) gives (2).

## 3. A single set of holes

Let $G$ have order $n$. Put $M=k\lceil4k n^{1/L}\rceil$. If $|kA|\ge n/2$, (2) supplies a subset $B$ of size at most $M$ with

```math
 |kB|\ge \tfrac34(n/2)^\lambda\ge\tfrac38 n^\lambda.
```

There are at most $(n+1)^M$ subsets of $G$ of size at most $M$, by listing their elements with blanks. Take

```math
 h=\left\lceil 8 M n^{1-\lambda}\log(2n)\right\rceil
```

independent uniform samples from $G$. For any one such $B$ with $|kB|\ge3n^\lambda/8$, the probability of missing $kB$ is at most

```math
 \exp\!\left(-\tfrac38 h n^{\lambda-1}\right)
 \le (2n)^{-3M}.
```

By a union bound there is a set $T$ of at most $h$ points meeting **all** these $kB$ at once. Consequently $T$ meets every $kA$ of size at least $n/2$. For fixed parameters with $1/L+1-\lambda\lt1$ we have $h=o(n)$. Once $h\le n/2$, the set $G\setminus T$ therefore cannot equal $kA$. This proves the theorem, with $f_k(G)\lt |T|\le h$.

Finally take $b=\lceil\log k\rceil$ and $L=\lfloor\log k/\log b\rfloor$ for large $k$. Then

```math
 \frac1L+1-\lambda
 =\frac1L+\frac2b-\frac1{b^2}
 =(1+o(1))\frac{\log\log k}{\log k}.
```

For each such $k$, the other factors in $h$ contribute zero to the upper exponent as $n\to\infty$. In particular, for every $\epsilon>0$ there is $k_0$ such that, for every fixed $k\ge k_0$ and every sufficiently large $n$ depending on $k,\epsilon$, one has $f_k(G)\le n^\epsilon$ for all abelian groups $G$ of that order.
