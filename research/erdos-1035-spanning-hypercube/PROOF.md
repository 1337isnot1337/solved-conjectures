# Erdős #1035: partial results only (the main question is NOT resolved here)

**Question (Erdős 1993).** Is there a constant $`c>0`$ such that every graph on $`N=2^n`$ vertices
with minimum degree greater than $`(1-c)N`$ contains a spanning copy of the hypercube $`Q_n`$?

**Status of this file.** It does not answer the question. It records two clean statements with complete
proofs: an exact reformulation of spanning-$`Q_n`$ containment as a perfect-matching problem, and a weak
"almost-spanning cube" theorem. The second one is near-folklore (a random bijection plus a union bound).
Both are recorded only because they are the strongest statements I could prove completely. The literature
check, the barrier analysis and the methods that fail are in NOTES.md.

Notation: $`G`$ is a graph on $`N=2^n`$ vertices, $`F=\overline{G}`$ is its complement, and
$`d_F(v)=N-1-d_G(v)`$. In $`Q_n`$, $`E`$ and $`O`$ are the even-weight and odd-weight vertices, with
$`|E|=|O|=M=N/2`$, and $`N(x)`$ is the cube neighbourhood of $`x`$.

## Lemma 1 (exact Hall reduction)

$`G`$ contains a spanning $`Q_n`$ if and only if there are a set $`W\subseteq V(G)`$ with $`|W|=M`$ and
a bijection $`\psi:O\to W`$ such that the following bipartite graph $`B_\psi`$ has a perfect matching.
Its parts are $`E`$ and $`U=V(G)\setminus W`$, and $`x\in E`$ is joined to $`u\in U`$ exactly when
$`u\psi(y)\in E(G)`$ for every $`y\in N(x)`$.

*Proof.* Suppose $`\varphi:V(Q_n)\to V(G)`$ is a bijection that maps cube edges to edges of $`G`$. Put
$`W=\varphi(O)`$ and $`\psi=\varphi|_O`$. For $`x\in E`$, every neighbour $`y`$ of $`x`$ lies in $`O`$, and
$`\varphi(x)\psi(y)\in E(G)`$. So $`x\mapsto\varphi(x)`$ is a perfect matching of $`B_\psi`$.

Conversely, let $`\mu:E\to U`$ be a perfect matching of $`B_\psi`$, and put $`\varphi=\psi\cup\mu`$. This is
a bijection $`V(Q_n)\to V(G)`$. Every cube edge has the form $`xy`$ with $`x\in E`$ and $`y\in O`$, because
$`Q_n`$ is bipartite with these classes. By the definition of $`B_\psi`$, $`\mu(x)\psi(y)\in E(G)`$, so
$`\varphi`$ embeds $`Q_n`$ in $`G`$. $`\square`$

Consequently, Hall's condition in $`B_\psi`$ is the whole difficulty. In $`B_\psi`$, the vertex
$`x\in E`$ is adjacent to $`U\setminus\bigcup_{y\in N(x)}N_F(\psi(y))`$. NOTES.md §2.2 explains why a
uniformly random $`\psi`$ already fails once $`c\ge K/n`$ with $`K>1/\ln 2`$, using complete multipartite
hosts.

## Theorem 2 (spanning almost-cube)

Let $`0<\varepsilon\le 1`$ and

```math
c(\varepsilon)=\frac{\varepsilon\,2^{-2/\varepsilon}}{2e}.
```

Let $`n\ge 1`$, and let $`G`$ be a graph on $`N=2^n`$ vertices with $`\delta(G)\ge(1-c)N`$ for some
$`c\le c(\varepsilon)`$. Then there is a bijection $`\varphi:V(Q_n)\to V(G)`$ under which every vertex
$`x`$ of $`Q_n`$ has fewer than $`\varepsilon n`$ neighbours $`y`$ with $`\varphi(x)\varphi(y)\notin E(G)`$.
Equivalently, $`G`$ contains a spanning copy of some subgraph $`Q'\subseteq Q_n`$ with
$`\delta(Q')>(1-\varepsilon)n`$.

*Proof.* Let $`\varphi`$ be a uniformly random bijection. Fix a cube vertex $`x`$ and condition on
$`\varphi(x)=v`$. The tuple $`(\varphi(y))_{y\in N(x)}`$ is then a uniformly random injective $`n`$-tuple
from $`V(G)\setminus\{v\}`$; note that $`n\le N-1`$. Put $`s=d_F(v)`$. Then $`s\le N-1-(1-c)N<cN`$, and

```math
\frac{s}{N-1}<\frac{cN}{N-1}\le 2c \qquad (N\ge 2).
```

Let $`X_x`$ be the number of $`y\in N(x)`$ with $`\varphi(y)\in N_F(v)`$; these are exactly the
neighbours with $`\varphi(x)\varphi(y)\notin E(G)`$. Put $`t=\lceil\varepsilon n\rceil`$, so that
$`\varepsilon n\le t\le n`$. For a fixed $`t`$-set $`T\subseteq N(x)`$, the probability that
$`\varphi(T)\subseteq N_F(v)`$ is

```math
\prod_{j=0}^{t-1}\frac{s-j}{N-1-j}\le\Big(\frac{s}{N-1}\Big)^{t}.
```

A union bound over all $`T`$, together with $`\binom{n}{t}\le(en/t)^t`$ and $`n/t\le 1/\varepsilon`$, gives

```math
\Pr\big(X_x\ge t\big)\le\binom{n}{t}(2c)^{t}\le\Big(\frac{2ec}{\varepsilon}\Big)^{t}\le 2^{-2t/\varepsilon}\le 2^{-2n}.
```

Here the third inequality uses $`2ec/\varepsilon\le 2^{-2/\varepsilon}`$, which is the choice of
$`c(\varepsilon)`$, and the last one uses $`t\ge\varepsilon n`$. The bound does not depend on $`v`$, so
it holds unconditionally. A union bound over the $`2^n`$ cube vertices gives

```math
\Pr(\exists x:\ X_x\ge t)\le 2^n\cdot 2^{-2n}<1.
```

So some bijection has $`X_x\le t-1<\varepsilon n`$ for every $`x`$. Delete from $`Q_n`$ the edges
$`xy`$ with $`\varphi(x)\varphi(y)\notin E(G)`$, and call the result $`Q'`$. Then
$`\deg_{Q'}(x)=n-X_x>(1-\varepsilon)n`$, and $`\varphi`$ embeds $`Q'`$ in $`G`$. $`\square`$

## Scope and limits

* Theorem 2 is weak. Losing a constant fraction of the degree at every vertex is far from Erdős's
  question, and the argument is the standard first-moment argument. The real question is whether the
  number of lost edges can be made $`0`$ for a fixed $`c>0`$. Random arguments cannot do this: they lose
  about $`cn`$ edges per vertex.
* For exact containment, the best uniform result I know remains Sauer–Spencer:
  $`2n\,\Delta(F)<N`$, that is, $`c\approx 1/(2n)`$. Kaul–Kostochka–Yu improve the constant to about
  $`0.6`$.
* I found no counterexample and no proof. NOTES.md gives the barriers. Halving recursions double the
  deficiency, and so do tile or fibre coarse-grainings. Regularity and blow-up methods would need
  $`\varepsilon\ll(1-c)^{\log_2 N}`$. Uniformly random partial embeddings fail on multipartite hosts
  already at $`c=K/n`$.
