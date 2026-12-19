# Which extension degrees allow the skew lines?

[Main results](README.md) · [Four-dimensional obstruction](paired.md) · [Sources](sources.md)

[Menezes, Theorem 2.1 and §4.2](https://arxiv.org/pdf/2609.22381v2#page=2) asks about extending a finite-difference line property beyond degree three. The line property itself extends much further than the box construction. Here is a precise version, with a necessity statement for the extension degree.

Write $k=\mathbb F_q$, $K=\mathbb F_{q^d}$ and $d\ge2$. For a permutation $\tau$ of $K$, let $\delta_h(s)=\tau(s+h)-\tau(s)$. Say the property holds in direction $h\ne0$ if for each $s$, with $c=\delta_h(s)$,
```math
 \delta_h(t)=c\quad\Longleftrightarrow\quad \tau(t)\in\tau(s)+kc, \tag{18}
```
and proportional values of $\delta_h$ are equal. Thus different fibers give disjoint nonparallel lines, which cannot lie in a common affine plane.

* A **power permutation** satisfying this in direction one exists exactly for $q$ even and $d$ odd.
* For $q>2$, the same criterion holds for an **arbitrary permutation required to work in all nonzero directions**.

For a power permutation the direction-one condition implies the all-directions condition by scaling the input by $h$ and the output by $\tau(h)$.

## Construction

Let $q$ be even and $d$ odd. Use the unique power permutation specified by
```math
 \tau(s)^{q+1}=s^2.
```
Indeed $q^d-1\equiv-2\pmod{q+1}$, so the power $q+1$ is invertible. This is the inverse of a Gold power composed with squaring. The calculation below extends the one in [Theorem 2.1](https://arxiv.org/pdf/2609.22381v2#page=2).

Fix $h\ne0$ and $c\ne0$. Injectivity of the power $q+1$ gives
```math
 \delta_h(t)=c
 \quad\Longleftrightarrow\quad
 (\tau(t)/c)^q+\tau(t)/c=1+h^2/c^{q+1}.
```
The kernel of $v\mapsto v^q+v$ is $k$, proving (18) for every attained $c$. Taking the relative trace gives
```math
 \mathop{\mathrm{Tr}}_{K/k}(h^2/c^{q+1})=1.
```
Indeed $d$ is odd. Replacing $c$ by $\lambda c$ for $\lambda\in k^\times$ multiplies the left side by $\lambda^{-2}$, so two proportional values force $\lambda=1$. At $d=3,h=1$ the trace equality is the trace–norm identity in the original theorem.

## Necessity

Suppose (18) holds for every nonzero direction. Normalize $f=\tau^{-1}$ by subtracting its value at zero. For every $a\ne0$ the fibers of $x\mapsto f(x+a)-f(x)$ are precisely the lines parallel to $a$. Indeed apply (18) in direction $h=f(x+a)-f(x)$, using the original inverse to choose the input with image $x$.

In odd characteristic this yields $f(x+2a)-f(x+a)=f(x+a)-f(x)$, so $f$ preserves midpoints. Taking $x=0$ first gives $f(2a)=2f(a)$ and then $f(u+v)=f(u)+f(v)$. The differences would be constant everywhere, impossible for $d\ge2$.

In even characteristic with $q>2$, the [difference argument](classification.md) from (8) through (9) gives the alternating polarization (15). The [radical count](paired.md) in Step 3 then forces $d$ odd. Neither step needs an offset.

Finally let $q=2$ and $d$ be even. A power permutation restricts to either the identity or squaring on the subfield of order four. For each of those four elements $s$ we have $\delta_1(s)=1$, contradicting the fiber size two in (18). This last step concerns powers only.

The all-directions hypothesis matters. These statements do not impose it on arbitrary permutations tested in just one direction. Nor does the existence of the lines by itself supply offsets, larger forbidden side lengths, or the conjectured higher-uniformity exponent.
