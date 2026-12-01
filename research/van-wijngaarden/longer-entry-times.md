# A longer lower bound for entry times

Use the [entry-time notation and elementary bounds](entry-times.md). Fix $0\lt\varepsilon\lt1$. Put $L=\log\log X$ and, for large $X$, let

```math
h=\left\lfloor(1-\varepsilon)\frac{L}{\log L}\right\rfloor.
```

**Theorem (partial).** Uniformly for every integer $m\ge2$, the number of $2\le n\le X$ whose orbit reaches the entire forward orbit $O(m)$ within $h$ iterations from $n$ is at most

```math
C_\varepsilon X\exp\!\left(-c_\varepsilon(\log X)^{\varepsilon/4}\right).
```

There is a single exceptional set of this size, independent of $m$, outside which at most $X^{1/2+o(1)}$ starts reach any one target orbit within $h$ steps. All asymptotics here hold for fixed $\varepsilon$.

## An exponential moment for the next divisor sum

For every fixed $\theta>0$ one can choose a constant $w>1$ so that, for sufficiently large $Y$,

```math
\sum_{t\le Y} w^{\Omega(\sigma(t))}
    \le Y\exp\!\left((\log Y)^{\theta/3}\right).
```

To see this, take an integer $r>\max(12/\theta,4)$ and set $w=(3/2)^{1/r}$. The function $f(t)=w^{\Omega(\sigma(t))}$ is multiplicative since $\sigma$ is multiplicative and $\Omega$ is completely additive. Bound its sum by $Y\sum_{t\le Y}f(t)/t$ and majorize the last sum by its Euler product over primes up to $Y$. In the logarithm of that product the terms from prime powers of exponent $e\ge2$ total $O(1)$, since

```math
w^{\Omega(\sigma(p^e))}\le \sigma(p^e)^{1/4}\le (2p^e)^{1/4},
\qquad \sum_p\sum_{e\ge2}p^{-3e/4}<\infty.
```

For the first powers, Hölder's inequality gives

```math
\sum_{p\le Y}\frac{w^{\Omega(p+1)}}p
 \le \left(\sum_{p\le Y}\frac1p\right)^{1-1/r}
      \left(\sum_{p\le Y}\frac{(3/2)^{\Omega(p+1)}}p\right)^{1/r}.
```

The second sum inside parentheses is at most twice the sum of $(3/2)^{\Omega(a)}/a$ over $a\le Y+1$. Its Euler product is $O((\log(Y+1))^{3/2})$ by Mertens' estimate, since the logarithm is bounded by $\tfrac32\sum_{p\le Y+1}1/p+O(1)$. Thus the displayed Hölder bound is $O_r((\log\log Y)(\log Y)^{3/(2r)})$. Our choice of $r$ makes this less than $(\log Y)^{\theta/3}$ with room for the contribution of higher powers. This proves the moment bound.

## Following the good histories

Take $\theta=\varepsilon/4$, with $w$ chosen for this exponent. Set $Y=X(1+2\log X)^h$. For large $X$, $Y=X^{1+o(1)}\le X^2$ and every orbit from $n\le X$ stays below or at $Y$ through step $h$, by the harmonic-sum bound for $\sigma(t)/t$. Write $n_j=\sigma^j(n)$ and define real thresholds

```math
D_j=(\log X)^\theta (AL)^{j-1},\qquad 1\le j\le h,
```

where $A$ is a sufficiently large constant depending only on $\varepsilon$. A history is good through index $i$ when $\Omega(n_j)\le D_j$ for all $1\le j\le i$. The elementary inverse-image bound from the preceding note gives at most

```math
B_i=\exp\!\left(C_0 L\sum_{j\le i,\ j\ge1}D_j\right)
```

good histories ending at any prescribed integer at time $i$, with $B_0=1$. If $j$ is the first bad step, exponential Markov's inequality bounds the number of possible $n_{j-1}\le Y$ by

```math
Y\exp\!\left((\log Y)^{\theta/3}-D_j\log w\right).
```

Each has at most $B_{j-1}$ good histories. For $j\ge2$ the sum of preceding thresholds is at most $2D_{j-1}$. Choose $A\ge8C_0/\log w$ so that $\log B_{j-1}\le D_j(\log w)/4$. Also $\log(Y/X)=O(hL)$ and $(\log Y)^{\theta/3}=o(D_1)$. Summing the resulting bounds over all $j$ shows that the number of starts with any bad step is $O_\varepsilon(X\exp(-c_\varepsilon D_1))$. These are the common exceptional starts.

Finally,

```math
\log D_h\le \theta L+(1-\varepsilon)\frac{L}{\log L}\log(AL)
           \le (1-\varepsilon/2)L
```

for all sufficiently large $X$. Thus $\log B_h\le2C_0 L D_h=o(\log X)$. At most $O(\sqrt Y+\log(2Y))$ endpoints belong to $O(m)$, uniformly in $m$. Multiplying by $B_h$ bounds the number of good starts hitting $O(m)$ by $X^{1/2+o(1)}$. Adding the common exceptional set proves the theorem.

## Many starts stay apart in both directions

Among the good starts up to $X$ there is a set of size $X^{1/2-o(1)}$ in which the first $h+1$ points of each trajectory, starting at step zero, avoid every point of each other trajectory. Indeed, draw an undirected edge between two good starts when either start hits the other's orbit by step $h$. Summing the good-start bound over targets gives at most $X^{3/2+o(1)}$ edges. There are $X(1-o(1))$ vertices. The independent-set bound $v^2/(2e+v)$ for a graph with $v$ vertices and $e$ edges gives the assertion.

Even in this set, two trajectories can meet after step $h$ on both sides. Whether a fixed pair stays disjoint at every depth is the gap to a negative answer to [problem 412](README.md).
