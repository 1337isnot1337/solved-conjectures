# A lossless graph at every input length

The encoder uses the following form of one-sided lossless expansion. For absolute constants $d\ge64$, $D\ge2$, $\alpha>0$, $n_0\ge8$ and every $n\ge n_0$, one can deterministically construct in polynomial time a simple bipartite graph with

* $n$ inputs of degree $d$ and $\lfloor n/4\rfloor$ outputs of degree at most $D$,
* at least $(1-\eta)d|U|$ neighbors for every input set $U$ of size at most $\alpha n$, where $\eta=1/256$.

This is a standard kind of ingredient. See [Golowich, *New Explicit Constant-Degree Lossless Expanders*](https://arxiv.org/abs/2306.07551) and the earlier work cited there. We give details for the exact sizes needed here. We use Golowich's local gadget idea, with the incidences of **walks with positions marked** supplying the outer graph. Keeping the diagonal term separate in the second moment allows us to choose the walk length before the gadget parameters.

## A fixed local graph

Fix $k\ge 8/\eta$ and an integer $\ell\ge 8/\eta$. There is a rational $\mu>0$ such that, for every sufficiently large $D$, a bipartite graph on $D$ inputs and $h=\lfloor D/(16k)\rfloor$ outputs exists with input degree $\ell$ and loss at most $\eta/2$ on sets of size at most $\mu D$.

For the proof choose independent uniform $\ell$-subsets of the outputs, one per input. Put $b=(1-\eta/2)\ell$ and $j=\lfloor bt\rfloor$ for a set of size $t$. Take $\mu$ small enough that $bt\le h$ when $t\le\mu D$. The probability of any failure at size $t$ is at most
```math
 \binom Dt \binom hj (j/h)^{\ell t}
 \le \left[\frac{eD}{t}\, e^b
              \left(\frac{bt}{h}\right)^{\ell-b}\right]^t
 \le \left[C(t/D)^{\eta\ell/2-1}\right]^t.
```
Here $h\ge D/(32k)$ for large $D$. We used $(eh/j)^j\le(eh/(bt))^{bt}$ by monotonicity. For instance we may take $C=3^{1+\ell}(32k\ell)^\ell$. Choose $\mu$ so that $32k\ell\mu<1$ and $C\mu^{\eta\ell/2-1}<1/4$. The sum over $t\ge1$ in the permitted range is less than one. All constants are effective. We will need just one such gadget, found once by exhaustive search.

## Regular walks

For each square size $a^2$ use the 8-regular Margulis graph on pairs modulo $a$. Its steps add twice the second coordinate, with or without one extra unit, to the first coordinate, or interchange the roles of the two coordinates, or apply the inverses of these four steps. Count labels even for loops and coincidences. [Hoory, Linial and Wigderson, §8, Theorem 8.2](https://webusers.imj-prg.fr/~julien.marche/Ref_GL_GT/LinialHooryWigderson_expander_survey.pdf#page=65) give the Gabber–Galil bound $5\sqrt 2$ for the second eigenvalue of the adjacency matrix.

Add eight loop labels at every vertex and take a fixed power of the resulting walk. This gives a symmetric normalized transition with norm at most $\lambda$ off the constants, for any fixed $\lambda>0$, since each lazy step contracts there by at most $(1+5\sqrt2/8)/2$. We can take the degree $r$ as large as needed by increasing the power. Its labels are sequences of steps, each acting by a permutation.

Choose
```math
 \lambda\le\mu\eta^2/256,\qquad
 \alpha=\mu^2\eta^2/256,\qquad D=r^{k-1}
```
with $D$ sufficiently large for the local construction. All of these choices precede the choice of $a$.

## Incidences and the loss estimate

The inputs are the $B=a^2D$ labeled walks with $k$ visited vertices, counting the starting vertex. For each position and vertex make a separate copy of the local graph. Exactly $D$ walks pass through each such pair, since the labels determine the starting vertex from the vertex at that position. Use those walks as the inputs of that copy in lexicographic order. The local outputs of all copies are disjoint. There are $ka^2h\le B/16$ outputs, the input degree is $d=k\ell$, and each output degree is at most $D$. The graph is simple since even repeated visits use different copies.

Fix a nonempty set $W$ of walks of density $u\le\alpha$. Call a copy crowded if more than $\mu D$ of its inputs lie in $W$. Let $f_i$ be the fraction of vertices at position $i$ with a crowded copy. Let $f$ be the average of the $f_i$. Counting incidences gives $f\le u/\mu$.

On a uniform labeled walk let $Z$ count visits to crowded copies. The probability of two such visits at distinct positions $i,j$ is at most $f_i f_j+\lambda\sqrt{f_i f_j}$ by applying the transition for $|i-j|$ steps to centered indicator functions. Consequently
```math
 \mathbb E[Z(Z-1)]\le k^2(f^2+\lambda f).
```
Write $v=\mathbb E[1_W Z]/k$. By Cauchy–Schwarz, retaining the restriction to $W$ on the diagonal term,
```math
 v^2\le \frac{u}{k^2}\mathbb E[1_W Z^2]
 \le u(v/k+f^2+\lambda f).
```
Thus the fraction of incidences from $W$ going to crowded copies satisfies
```math
 \frac vu\le\frac1k+\sqrt{\frac{\alpha}{\mu^2}+\frac{\lambda}{\mu}}
 <\frac\eta2 .
```
The other copies contribute at least $(1-\eta/2)^2d|W|\ge(1-\eta)d|W|$ distinct neighbors.

Finally take $n_0=4D$ and the least $a$ with $a^2D\ge n$. Then $B\le4n$. Keep the first $n$ walks, and pad the outputs with isolated vertices to $\lfloor n/4\rfloor$. The loss guarantee continues to apply because $\alpha n\le\alpha B$. Listing the walks, sorting incident labels and building the graph costs polynomial time in $n$. The constants in this proof are large and do not suggest a practical implementation.
