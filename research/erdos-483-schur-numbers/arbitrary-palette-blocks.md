# Limits of the triangle-Ramsey palette construction for Schur numbers

OpenAI's superexponential construction for multicolour triangle Ramsey numbers builds equal blocks, each labelled by a palette of $t$ missing colours. Edges internal to a block avoid its palette. An edge between different blocks has a colour in the symmetric difference of their palettes. To transfer that construction directly to Schur numbers, one must also colour pairs by their distance. The bounds below allow **arbitrary** partitions into blocks and include the boundary effects on an integer interval. [Primary construction, Chapter 9, Lemma 2.3 and Proposition 3.1](https://cdn.openai.com/pdf/ten-proofs-oai.pdf#page=233)

Let $n$ be the number of vertices, $s$ the size of a largest block and $t$ the average palette size at a uniformly chosen vertex. The one-step gain $n/s$ satisfies the following bounds under the two palette rules above.

| Pair colouring | Upper bound for the gain |
| --- | --- |
| Every colour graph is regular, with its own degree | $4\cdot 4^t$ |
| Colour depends on the positive difference on $[0,n-1]$ | $O((t+1)^2 4^t)$ |
| Colour depends on the difference up to sign in a cyclic group of prime order | $1+t+\sqrt{t^2+2t}$ |

The proofs apply even without assuming that every colour graph is triangle-free. The palette rules supply the restrictions used here. Prior work rules out a superexponential gain for coset blocks, coordinate subcubes and certain residue-class interval partitions. The estimates here do not require a geometric description of the blocks. [Earlier difference-invariant palette analysis](https://erdosproblems.ai/wiki/research/schur_number_growth/invariant_palette_rule)

## Regular colour graphs

Discard unused colours from the palettes. For a used colour $c$, put $`S_c=\{x:c\in P(B_x)\}`$, where $P(B_x)$ is the palette of the block containing $x$, and put $q_c=|S_c|/n$. Then $\sum_c q_c\le t$. Each cross-block edge of colour $c$ has exactly one endpoint in $S_c$, and each internal edge of colour $c$ has neither. In particular $S_c$ is independent in that colour. Write $d_c$ for its degree, constant at all vertices. Counting endpoints gives $q_c\le1/2$ and the identity

```math
J:=\sum_c d_c(1-2q_c)=\frac1n\sum_B |B|(|B|-1)\le s-1 .
```

Take $`H=\{c:d_c\ge s\}`$, let $h=|H|$, and let $u=\sum_{c\notin H}q_c$. The identity gives

```math
h\le 2(t-u)+1,\qquad
\sum_{c\notin H} d_c \le J+2su\le s(1+2u).
```

Group vertices by the membership bits of their palettes on $H$. A vertex can have at most $s-1$ neighbours in its own block. Its edges to other blocks with the same membership bits all have colours outside $H$. Each group therefore has size at most $s+\sum_{c\notin H}d_c$. There are at most $2^h$ groups. This gives

```math
\frac ns \le 2^{2t-2u+1}(2+2u)\le 4\cdot4^t ,
```

using $1+u\le 2^{2u}$ for $u\ge0$.

The exponential base 4 for the *mean* palette size is attained. Take all integers $0,\ldots,2^m-1$ as singleton blocks and use the indices of the 1-bits as the palette of each vertex. For a pair take the index of its least significant differing bit. This belongs to the symmetric difference and depends only on the exponent of 2 in the difference. The colouring is also regular on the cyclic group of order $2^m$. Here $t=m/2$ and $n/s=4^t$. This example does not have a constant palette size across blocks.

## Interval colourings

Let $q_c$ have the same meaning, and use $n$ consecutive integer vertices. Put $\delta=1/(2(t+1))$, $a=t/(2(t+1))$. When $t=0$, cross edges are impossible, so assume $t>0$. Call a colour heavy if $q_c>a$. There are at most $t/a=2(t+1)$ heavy colours.

For a light colour $c$ and a distance $1\le d\le\delta n$ of that colour, there are $n-d$ pairs with difference $d$. At most $2nq_c$ of these pairs meet $S_c$, as an integer is in at most two pairs at that distance. Every remaining pair is internal. Thus the number of internal pairs at distance $d$ is at least

```math
n-d-2nq_c\ge n(1-\delta-2a)=\delta n .
```

There are at most $n(s-1)/2$ internal pairs in total. Consequently at most $(s-1)/(2\delta)$ light distances lie in this range. Partition the vertex interval into consecutive windows of $\lfloor\delta n\rfloor+1$ vertices, allowing a shorter last window. The number of windows is at most $1+1/\delta$. Within one window, further group vertices by their heavy-colour membership bits. For a fixed vertex, at most $s-1$ other members of its group are in its own block. Every other member gives a light distance in the range just counted, with at most two points per distance. Therefore

```math
\frac ns \le (1+1/\delta)^2 2^{2(t+1)}
=4(2t+3)^2 4^t .
```

The proof uses only degrees of individual short distances. It allows unequal block sizes and arbitrary membership patterns inside a window.

## Prime cyclic colourings

Write $p=n$. The set of differences of colour $c$ has size $d_c$. Its disjointness from $S_c-S_c$ follows from independence. If $S_c$ is nonempty, Cauchy–Davenport gives $|S_c-S_c|\ge\min(p,2|S_c|-1)$. The first alternative would leave no differences of this colour. For empty $S_c$ the following upper bound holds trivially. Thus $d_c\le p(1-2q_c)+1$. Combining this with the regular identity yields

```math
\sum_c d_c^2\le pJ+\sum_c d_c\le ps-1 .
```

Since $\sum d_c=p-1$, we have $p-s\le 2\sum q_c d_c$. By Cauchy–Schwarz and $q_c\le1/2$ this gives $(p-s)^2\le 2tps$. Solving the quadratic gives the stated bound.

More generally, in a finite abelian group of order $n$ and least prime divisor $\ell$, the stabilizer of a nonempty $S_c-S_c$ is proper and so has size at most $n/\ell$. Kneser's addition theorem then gives $d_c\le n(1-2q_c)+n/\ell$, also valid for empty $S_c$. The same argument yields

```math
(n-s)^2\le 2t\bigl(n(s-1)+n(n-1)/\ell\bigr).
```

This records the dependence on small prime factors when prime-order estimates are transferred to another group. [Kneser's theorem](https://arxiv.org/abs/1303.3539)

## Consequence for the counterexample route

For a stage with equal blocks and palettes of size $t$, the gain equals the number of blocks. Chapter 9 sets $t=s_0\lceil\log H\rceil$ and gives, at any fixed stage $j$, at least $j^t/\exp(o(t))$ blocks as $H$ tends to infinity, by its inequality (12). Indeed the logarithm of the denominator there is $O(\log s_0+s_0\log(j\lceil\log H\rceil))=o(t)$. At each fixed $j\ge5$ this is larger than any fixed polynomial in $t$ times $4^t$. Hence that stage cannot retain its palette rule, block sizes and colours while becoming a distance colouring on an interval or a symmetric Cayley colouring. Changing block shapes alone cannot repair the transfer. Iterated stages each satisfying the interval bound with positive integer palette cost $t_j$ still have total gain at most exponential in $\sum_j t_j$.

An arbitrary Schur-free colouring need not come with such a palette decomposition. The bound rules out a direct use of this particular superexponential construction for #483. It leaves other lower-bound constructions and the general exponential upper bound open.
