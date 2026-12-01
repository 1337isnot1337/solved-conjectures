# Exact optimal block sizes below integer squares

Write $b(v)$ for the largest possible minimum block size of a nontrivial pairwise balanced design on $v$ points. Let $q=n+d$ be the least projective-plane order at least $n$. For large $n$ with $0\le d\le n^{1/16}$, the following values are exact.

| Number of points $v=n^2-m$ | $b(v)$ |
| --- | --- |
| $m=d^2$ | $n-d$ |
| $d^2<m\le(d+1)^2$ | $n-d-1$ |
| $(d+1)^2<m\le\sqrt n$ | $n-d-2$ |

The proof uses an arbitrary plane of the least available order. In particular, on the last range the optimal block size determines that order exactly through $q=2n-2-b(v)$. As an application to the full Erdős–Larson question, any universal constant in its strict block-size inequality must be at least four.

## Constructions in the least available plane

Fix a point $O$ and delete $O$ and the other $q$ points on each of $2d+1$ rays of its pencil. The remaining set has $q(q-2d)=n^2-d^2$ points. Surviving rays have $q$ points and each line avoiding $O$ has $q-2d=n-d$.

If $1\le m-d^2\le2d+1$, delete this many points on a single surviving pencil ray. That ray retains at least $q-(2d+1)=n-d-1$. Every other surviving line loses at most one point. This covers the middle row, including its upper endpoint.

For the last row delete $m-d^2$ points with no three collinear. The available set contains $(1-o(1))q^2$ points. After choosing $j<m-d^2\le\sqrt n$ points, their union with the secants of all chosen pairs has size at most $j+\binom{j}{2}(q+1)\le(1/2+o(1))q^2$, so the choice is possible. Each surviving line loses at most two points. In all three constructions the traces give a pairwise balanced design with proper blocks.

## The upper bounds over all designs

Each of these sizes is larger than $V(n-1)=n^2-n+1$, where $V(z)=z^2+z+1$. Any plane into which a witness embeds must therefore have order at least $q$. For $m>0$ in the displayed ranges, $\lfloor\sqrt v\rfloor=n-1$.

We use Shrikhande and Singhi's Theorem 1.1: if every block has size at least $\sqrt v-c$, then for $v$ sufficiently large compared to a fixed polynomial in $c$ of degree at most 30, the design embeds in a plane of order at most $\lfloor\sqrt v\rfloor+c+1$. The polynomial threshold holds uniformly here for $c\le d+1$ since $v$ grows like $n^2$ and $30/16<2$. [Embedding theorem and degree bound](https://www.academia.edu/28761914/On_a_problem_of_Erd%C5%91s_and_Larson)

For the first row, if $d\ge1$ a minimum of at least $n-d+1$ permits $c=d-1$ and hence an ambient order of at most $n+d-1$, contradicting the choice of $q$. For $d=m=0$ use the elementary inequality $v\ge1+b(b-1)$ for a design of minimum block size $b$: a point outside a block lies on a different line to each of at least $b$ points of that block. This gives $b(n^2)\le n$.

For the middle row suppose there were a design with minimum at least $n-d$. With $c=d$ its ambient order must be $q'=q$. For the last row suppose there were a design with minimum at least $n-d-1$. With $c=d+1$ the ambient order $q'$ must lie between $q$ and $q+1$. Write $q'=n+d'$. In both cases $m>(d')^2$.

In this ambient plane the number of holes is
```math
H=(2d'+1)q'+m+1-(d')^2.
```
An exceptional line contains at most one design point and thus at least $q'$ holes. There are at most $2d'+1$ exceptional lines. Otherwise the union of $2d'+2$ of them has at least $(2d'+2)q'-\binom{2d'+2}{2}$ holes, exceeding $H$ since $q'>(d')^2+3d'+m+2$ for large $n$.

The union of at most $2d'+1$ lines has at most $(2d'+1)q'+1$ points: each line after the first adds at most $q'$ points. Since $m>(d')^2$, there is a hole outside every exceptional line. All $q'+1$ lines through that hole trace blocks, and their traces partition the design points. Hence the minimum is at most
```math
\left\lfloor\frac{v}{q'+1}\right\rfloor
\le\left\lfloor\frac{v}{q+1}\right\rfloor
= n-d-1+\left\lfloor\frac{(d+1)^2-m}{q+1}\right\rfloor .
```
The last floor is zero in the middle row and minus one in the last row. This contradicts each proposed improvement and proves the table.

## An unconditional lower bound for the conjectured constant

Choose the arithmetic progression $n\equiv1\pmod4$, $n\equiv3\pmod9$, $n\equiv6\pmod{49}$. No plane has order $n$ or $n+1$. The first order is one modulo four with the prime 3 dividing it exactly once. The second is two modulo four with the prime 7 dividing it exactly once. Both fail the Bruck–Ryser necessary condition that these orders be sums of two squares. [Bruck and Ryser](https://doi.org/10.4153/CJM-1949-009-2)

Take $m=\lfloor\sqrt n\rfloor$. For all large $n$ in the progression, $b(n^2-m)\le n-4$. Indeed if its minimum were at least $n-3$, the embedding theorem with $c=3$ would supply an order at most $n+3$. Thus the least order would have $d=2$ or $3$, and the last row of the table would apply, giving $b(n^2-m)=n-d-2\le n-4$.

As $\sqrt{n^2-m}=n-o(1)$, the limsup of the optimal deficit is at least four. This rules out every universal constant below four. The existence of any fixed constant greater than or equal to four remains open here.
