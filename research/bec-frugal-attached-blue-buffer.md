# Frugal red leftovers permit much heavier attachments to a blue buffer

**Status:** Structural partial for Bollobás–Eldridge–Catlin, in the original graph-packing problem (no placement lists in the statement). Direct written self-audit only; no independent review, formalization, priority claim, or unrestricted resolution.

Assume the same clustered core, external-degree and smooth-interface hypotheses as in the [attached-buffer theorem](https://github.com/1337isnot1337/solved-conjectures/blob/592d72c8cd27e86cc048d18f64b3eeb1e642bd03/research/bec-separated-sublinear-blue-buffer.md), with $s+2\le L\le4s$, sufficiently large $s$, red maximum degree at most $s$, and buffer size $N=Lh$. The core has $L$ blue clusters of size $s-h$, external core degree at most $\eta s$ for small enough fixed $\eta$, and at most a fixed $k$ core neighbors in any particular other cluster at each vertex. The buffer may be adjacent to the core. Let $a$ be the maximum blue core-to-buffer degree, $b$ the maximum blue buffer-to-core degree, and $D$ the maximum blue degree within the buffer. As before,
```math
1000\sqrt{s}(\log s)^{3/2}\le h\le s/4.
```
Write $p=\lceil (\log s)^2\rceil$, $t=\lceil 6s/p\rceil$, and take
```math
T=\min\{s,\lceil (e-1)(h+2)+5t\log s\rceil\}.
```
For $h\le s^{2/3}$ we can additionally take the minimum with $16t$. A sufficient condition for packing is
```math
sa+T\bigl((D-a)_++b+D\bigr)\lt N.
```
In particular, for $h$ of order $\sqrt{s}(\log s)^{3/2}$, one can take $a\le h/8$ and both $b,D\le h(\log s)^2/1000$ for all sufficiently large $s$. The maximum red degree need not be decreased. Unlike the earlier sufficient condition, the buffer's internal and outgoing degrees can be larger than a constant multiple of $h$ by a factor of order $(\log s)^2$. For $L=s+2$ the theorem applies at the exact BEC threshold when both actual graph degrees are $s$.

## Select the red leftover set with low incoming degree

Use the groups and equitable color classes of the earlier [core proof](https://github.com/1337isnot1337/solved-conjectures/blob/592d72c8cd27e86cc048d18f64b3eeb1e642bd03/research/bec-separated-sublinear-blue-buffer.md#find-a-nearly-full-independent-red-core). For clarity, its group bound also holds for $L\le4s$: take $q_i$ summing to $L$, differing by at most one, so $s/(2p)\le q_i\le5s/p$. A uniformly random partition into groups of orders $sq_i$ gives at most $q_i+b_0$ neighbors of every red vertex in each group, where $b_0=\lceil100\sqrt{s\log s/p}\rceil$. The same hypergeometric estimate $\exp[-b_0^2/(2(q_i+b_0))]$ and a union bound over at most $4s^2p$ pairs apply. Every red vertex has at most $t$ neighbors in a group for large $s$. Inside group $i$, color equitably with $r_i=q_i+b_0+1$ colors by [Hajnal–Szemerédi](https://doi.org/10.1017/S0963548307008619); each class has at least $s-h$ vertices by the same deficit bound $s(b_0+1)/q_i+1\le h$.

Independently in each group, now choose the $q_i$ retained colors uniformly, and from each retained class choose $s-h$ vertices uniformly to keep. The red leftover set $Z$ has size $N$ exactly. A vertex in a class of size $c$ in group $i$ survives with probability $(q_i/r_i)(s-h)/c$. Since $c\le sq_i/r_i+1$ and $r_i/q_i\le2$ for large $s$, its discard probability is at most $(h+2)/s$.

For a fixed red vertex, let $X_i$ count its neighbors discarded in group $i$. These variables are independent across groups after the grouping and coloring are fixed, satisfy $0\le X_i\le t$, and have sum of expectations at most $h+2$. For $\lambda>0$, convexity of the exponential gives
```math
\mathbb E\exp\left(\lambda\sum_i X_i/t\right)
\le \exp\left((e^\lambda-1)(h+2)/t\right).
```
Taking $\lambda=1$ shows that the probability the total exceeds $(e-1)(h+2)+5t\log s$ is at most $s^{-5}$. If $h\le s^{2/3}$ instead take $\lambda=(\log s)/4$; the expectation bound in the exponent is $O(s^{-1/12}(\log s)^2)=o(1)$, and the probability the total exceeds $16t$ is at most $e^{o(1)}s^{-4}$. A union bound gives a choice with at most $T$ neighbors in $Z$ at **every** red vertex, including those outside $Z$. Which vertices were kept does not alter the exact class sizes, independence of a retained class, or the bound of $t$ red neighbors in any class. The earlier random layout and local lemma therefore still pack the core: the weighted endpoint tails are unchanged up to the constant in $O(s/p)$, and there are $O(s^3)$ tests since $L\le4s$.

## Glue by the deterministic switch rather than a second local lemma

Freeze the core packing. Regard the red leftover vertices and the blue buffer slots as one complete allowed factor, and start from any assignment between them. Use the [factor-local walk switch](https://github.com/1337isnot1337/solved-conjectures/blob/d64393ea776a225ec14de501bf03d097787c6a69/research/bec-mixed-list-degree-load-repair.md), with red vertices as sources and blue vertices as cells. For a red pivot $z$ mapped to $w$, the first walk sum counts the buffer neighbors of the images of the red neighbors of $z$. It is at most
```math
a\,d_R(z,V(R)\setminus Z)+D\,d_R(z,Z)
\le sa+T(D-a)_+ .
```
The other walk sum counts the red neighbors in $Z$ of the preimages of the blue neighbors of $w$. The all-vertex frugality bound gives at most $T(b+D)$, even for blue neighbors in the core. The hypothesis makes the sum strictly below $N$, the number of allowable partners before the collision tests. Thus a legal swap removes a collision incident with the buffer and creates none, as in the cited switch. No core vertices move. After finitely many swaps there are no collisions.

This improves the buffer attachment condition by bounding the red degree into the leftover set itself, not by changing the red degree cap or assuming independent edges across the final packing. The full conjecture is not implied: the blue smooth clustering and directional attachment condition remain assumptions. The scope is different from the fixed-degree exact results and general fixed-slack asymptotic result in [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) and [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1), and retains the [unverified Kun announcement qualification](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7649945044).
