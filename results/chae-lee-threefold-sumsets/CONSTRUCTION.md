# Two sets of possible summands

We give a sufficient condition for every set with few holes to be a $k$-fold sumset. The proof has two tasks. First we make the unwanted mixed sums easy to exclude. Then we show that excluding them leaves a representation of every required point.

## Parameters and geometry

Fix $k\ge3$ and put

```math
 r=k-1,\qquad h=n^{r/(r+2)},\qquad q=n^{2/(r+2)},\qquad hq=n.
```

Let $G$ be an abelian group of order $n$ in which multiplication by $k$ is a bijection. Let $U$ be an integer with $10\log n\le U=n^{o(1)}$. All statements are for sufficiently large $n$ at fixed $k$. Write $jX$ for the set of sums of $j$ elements of $X$ with repetition. For an integer $a$, let $G[a]$ denote the kernel of multiplication by $a$.

Assume that for $1\le a\le r$, either multiplication by $a$ vanishes identically on $G$ or $|G[a]|\le U$. This permits all characteristics for elementary abelian groups.

**Construction lemma.** Let $T\subseteq G$ have size $t\le q/U^{100k^2}$. Suppose we can choose a set $D$ of size $b$ satisfying

```math
 h/U\le b\le hU,\qquad |jD|\le hU\quad (1\le j\le k),
 \qquad \max_{x\in G}|T\cap(x+rD-rD)|\le U .
```

Write $Y$ for the sums with at least $b^{r-1}/(2U^2)$ ordered representations in $D^r$. Suppose there is also a set $P_0$ such that

```math
 |jP_0|\le qU\quad(1\le j\le k),\qquad |P_0+Y|\ge n/(2U).
```

Then there is a set $A\subseteq G$ with $kA=G\setminus T$.

The [geometric constructions](GEOMETRY.md) supply these inputs. Note that $|Y|\ge b/2$. Indeed the unpopular sums together account for at most $|rD|b^{r-1}/(2U^2)\le b^r/2$ tuples and one sum has at most $b^{r-1}$ representations.

## Many ways to shift a popular sum

Take the union $P$ of $16U^{14r+5}$ independent uniform translates of $P_0$. We can arrange both

```math
 |jP|\le qU^{30k^2}\quad (1\le j\le k),\qquad
 |\{c\in P:g-c\in Y\}|\ge U^{14r+4}\quad(g\in G).
```

For the first bound take the union over the at most $(16U^{14r+5})^j$ choices of translating elements in $jP$. For the second fix $g$. Until we have collected $U^{14r+4}$ distinct shifts, a new translate supplies a fresh one with conditional probability at least

```math
 \frac{|P_0+Y|}{n}-U^{14r+4}\frac{|P_0|}{n}
 \ \ge\ \frac{1}{3U}.
```

The subtraction bounds the chance of hitting any previously collected shift. Thus the chance of failure is bounded by the lower tail of a binomial variable of mean $(16/3)U^{14r+4}$. For example, at each draw one can couple a success of probability $1/(3U)$ inside the conditional success event until the quota is reached. The Chernoff bound and a union bound over $g$ suffice.

## Moving all the holes together

Replace $T$ temporarily by $T'=T+z$ with $z$ uniform in $G$. Its maximum load on translates of $rD-rD$ is unchanged. We can impose the following conditions simultaneously.

```math
 T'\cap\left(kD\ \cup\ \bigcup_{j=1}^{k} jP\right)=\varnothing,
 \qquad
 |F_i|\le b^{2/r}U^{-50k^2},
 \quad F_i=iD\cap (T'-(k-i)P),\quad 1\le i\lt r .
```

Indeed the expected size of the first intersection is at most $t(hU+kqU^{30k^2})/n=o(1)$ since $q\le h$. For each $i$ the expected size of $F_i$ is at most

```math
 \frac{t}{n}|iD|\,|(k-i)P|
 \le tU^{30k^2+1}
 \le b^{2/r}U^{-70k^2+1+2/r}.
```

Apply Markov's inequality to these finitely many conditions. In particular $0\notin F_i$, since $T'$ misses $(k-i)P$. From here on write $T$ for the translated set. At the end we translate $A$ by $-w$ where $kw=z$.

## Which sums need to cover the complement?

Sample $B\subseteq D$ independently at each point with probability

```math
 \theta=b^{-(r-1)/r}U^{-10}.
```

Define $C$ using the full sample and define $B'$ by deletion.

* Take $C$ to be all $c\in P$ for which $(rB+c)\cap T=\varnothing$.
* For $1\le i\lt r$, consider every $i$-tuple in $B$ whose sum belongs to $F_i$. For each point of multiplicity $a$ in such a tuple, delete that point if multiplication by $a$ does not vanish identically on $G$. Every offending tuple loses a point, since its sum is nonzero. Do the deletions simultaneously and call the survivors $B'$.

The set $A=B'\cup C$ satisfies $kA\subseteq G\setminus T$. Pure sums lie in $kD$ or $kP$. Mixed sums with $r$ terms from $B'$ are safe by the definition of $C$. All the other mixed sums are safe by the deletions. We show that **the single type $rB'+C$ covers the entire complement** with positive probability.

Fix $g\notin T$ and set

```math
 Z=T\cap(g+rD-rD),\qquad M=U^{14r}.
```

For each candidate $c\in P$ with $g-c\in Y$, the desired sum is $g-c$. If an $r$-fold sum of $B$ rules out this choice of $c$, its sum must be in $Z-c$. Indeed the difference from $g-c$ is in $rD-rD$. We have $|Z|\le U$. Drop candidates belonging to $`Z\cup\{g\}`$ and choose $M$ remaining candidates so that the lists

```math
 (\{g\}\cup Z)-c
```

are pairwise disjoint. Each choice precludes at most $(U+1)^2$ candidates by subtraction. The original quota is sufficient. All these sums are nonzero, and a desired sum differs from every forbidden sum in its list.

The [sampling lemma](SAMPLING.md) gives failure probability $o(1/n)$ for this $g$. It accounts for both exclusions, including all repeated summands. Its bounds are uniform in $g$ and in the chosen lists. Taking the union bound over $g$ gives the required sample. Undoing the translation gives the construction lemma.
