# Counting unit tiles with several coordinates per prime

Let $p$ be prime and put $d=p-1$. In every proper dissection of a cube of side $p$ into integer-sided cubes, the number $U$ of unit cubes satisfies

```math
 U\ \ge\ p^d\exp\!\left(-O\!\left(\frac{p(\log\log p)^4}{(\log p)^2}\right)\right).
```

The implied constant is absolute. The estimate improves the loss in the [one-coordinate signed weight](prime-board.md). It applies to all integral tilings of this board. The full cutoff problem also allows arbitrary primitive outer side lengths. [Erdős problem 769](https://www.erdosproblems.com/769)

## A bounded function on a block of coordinates

Write $u=p\bmod q$ and $r_q=\min(u,q-u)$ for each prime $q<p$. For one coordinate sampled uniformly from the $p$ unit cells, the probability that its residue modulo $q$ belongs to the first $u$ residues exceeds the corresponding probability for a uniform residue by

```math
 \Delta_q=\frac{u(q-u)}{pq}\ge\frac{r_q}{2p}.
```

In a block of $k$ coordinates, let $E$ denote the event that the proportion of these residues exceeds the midpoint of the two probabilities. Define the periodic function $W_q$ to be the indicator of $E$ minus its mean under $k$ independent uniform residues. Then $|W_q|\le1$, its mean under uniform residues vanishes, and its mean on the board is at least

```math
 1-2\exp(-k\Delta_q^2/2)\ \ge\ 1-2\exp(-kr_q^2/(8p^2)).
```

Indeed both error probabilities are bounded by the one-sided concentration inequality for a sum of independent Bernoulli variables. [Hoeffding, Theorem 2](https://doi.org/10.1080/01621459.1963.10500830)

With a single coordinate, we can instead use the indicator of the first $u$ residues minus $u/q$. Its board mean is exactly $\Delta_q$. Assign disjoint blocks to the primes, give unused axes constant weight one, and multiply the functions. The mean factors over the entire board. For a tile of side divisible by $q$, the residues of its cells are uniform on the block assigned to $q$, so the total weight of this tile is zero. Every side between 2 and $p-1$ has such a prime divisor. The integrality of tile corner coordinates follows by tracing a generic coordinate line from the boundary. Each unit tile contributes at most one, proving that $U/p^d$ is at least the product of the board means.

## How many coordinates are needed

Set $L=\log p$, $l=\log L$ and $Y=p/L^3$. For $Y\le t\le p$ let $N(t)$ count primes $Y<q<p$ with $r_q\le t$. For some integer $1\le j\le L^3+1$ every such prime lies in the interval with endpoints $(p-t)/j$ and $(p+t)/j$. Each interval has length $2t/j\gg p/L^6$, whose logarithm is at least $L/2$ for all sufficiently large $p$. The Brun–Titchmarsh bound for primes in an interval gives

```math
 N(t)\ll \sum_{j\le L^3+1}\frac{t}{jL}\ll \frac{tl}{L}.
```

The bound also covers interval endpoints by enlarging the intervals by one. [Montgomery and Vaughan, Theorem 2, modulus one](https://doi.org/10.1112/S0025579300004708)

Choose a sufficiently large absolute constant $C$ and put $T=Cpl^2/L$. For each $q>Y$ with $r_q\ge T$ assign

```math
 k_q=\left\lceil32l\,(p/r_q)^2\right\rceil
```

coordinates. Every other prime gets one. To count the cost, separate the large residues into intervals $[2^jT,2^{j+1}T)$ up to $p$. Since $N(t)\ll tl/L$, the sum of $1/r_q^2$ across these intervals is $O(l/(LT))$ by the geometric series. In the last interval one can replace its upper endpoint by $p$. Thus the total number of assigned coordinates is at most

```math
 \pi(p)+O\!\left(\frac{p^2l^2}{LT}\right)
 =O(p/L)+O(p/C).
```

Choosing $C$ large and then $p$ sufficiently large makes this at most $p-1$.

Each of the large blocks has board mean at least $1-2L^{-4}$. All these blocks together cost $O(p/L^5)$ in the negative logarithm of the product. Each remaining one-coordinate block costs at most $\log(2p/r_q)$. The primes $q\le Y$, together with the primes $q>Y$ with $r_q<Y$, number $O(Y/L+Yl/L)$. Their total logarithmic cost is $O(pl/L^3)$. The remaining primes have $Y\le r_q<T$, number at most $N(T)=O(pl^3/L^2)$, and each costs $O(l)$. This proves the bound.

The loss in this argument can exceed $\log p$. In particular, the estimate allows fewer than $(p-1)^{p-1}$ unit tiles and does not prove Erdős's original strict inequality for the cutoff.
