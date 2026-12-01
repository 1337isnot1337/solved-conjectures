# Can a dominant colour at each distance transfer the Ramsey construction?

**Result.** Even after permuting all the vertices of the last stage of the Chapter 9 triangle-Ramsey construction, there are at least $n\exp(-O(t))=n^{1-o(1)}$ cyclic displacements for which no colour accounts for more than two thirds of the pairs. Here $n$ is the number of vertices, $t$ is the size of one block palette, and the construction parameter $H$ tends to infinity. On an ordinary interval, for every fixed $\epsilon\in(0,1/3)$ there are at least $n\exp(-O_\epsilon(t))$ such failures for the threshold $2/3+\epsilon$, already among the first $\lfloor\epsilon n\rfloor$ distances. These are counts of failed distances. They do not assert that the fraction of failures is bounded away from zero.

A dominant colour above two thirds would give a direct way to round a triangle-free colouring to a distance colouring. Indeed, if three edges of a cyclic triangle had the same dominant colour, a uniform translate would preserve the predicted colour on all three edges with positive probability, by the union bound. The [exact palette obstruction](arbitrary-palette-blocks.md) alone does not address this relaxation.

## Most colours occur in few block palettes

Here are the specific facts needed from the source. At the last stage there are $B$ equal-sized blocks of $s=n/B$ vertices, indexed by distinct $t$-subsets of $[Ht]$. At a cross-block edge its colour is in exactly one of the two palettes. With $m=\lceil2H\log H\rceil$, $s_0=m(m+1)+1$, $\ell=\lceil\log H\rceil$ and $t=s_0\ell$, the packing inequality (12) gives

```math
B\ge \frac{\binom{Ht}{t}}{s_0(e^2H\ell^2)^{s_0}} .
```

For clarity, the first bound in (12) has the exact binomial numerator and a covering-ball denominator. The proof bounds that denominator by the one displayed here. Consequently $\log B\ge t\log H-O(t)$, $\log\binom{Ht}{t}-\log B=O(t)$, and $\log t=O(\log H)$. [OpenAI, Chapter 9, (5), Lemma 2.3 and Proposition 3.1](https://cdn.openai.com/pdf/ten-proofs-oai.pdf#page=233)

Choose a uniform block and let $q_c$ be the probability that it has colour $c$ in its palette. These are also the palette frequencies over vertices. Set $p=1/H$. Write $h$ for binary entropy in natural logarithms and $D(x\Vert p)$ for the relative entropy of two Bernoulli laws. Entropy subadditivity on the membership bits gives $\log B\le\sum_c h(q_c)$. Since $\sum_c q_c=t$, we obtain

```math
\sum_c D(q_c\Vert p)
=Ht\,h(p)-\sum_c h(q_c)
\le O(t).
```

For the last inequality, $`Ht\,h(p)-\log\binom{Ht}{t}\le\log(Ht+1)`$: the binomial distribution with parameters $Ht,p$ has a mode at its integer mean $t$. Its probability there is at least $1/(Ht+1)$. For any fixed $\beta>0$, a colour with $q_c\ge\beta$ contributes at least $\beta\log H-\log 2$ to the relative entropy. The number $r$ of these colours is $O_\beta(t/\log H)$. The elementary triangle Ramsey bound $`R_r(3)\le 2+e\,r!`$ consequently gives $\log R_r(3)=O_\beta(t)$. When there are no such colours, use a clique bound of 1.

## Cyclic order

Specify any cyclic ordering of the $n$ vertices. For each nonzero displacement $d$, let $b_d$ be the fraction of sources $x$ for which $x$ and $x+d$ are in the same block. Then $\sum_{d\ne0}b_d=s-1$. A proportion at most $2q_c+b_d$ of the pairs of displacement $d$ have colour $c$, since a cross-block edge of this colour must meet the vertices whose palette contains it.

Take $\beta=1/6$. If $b_d\le1/3$ and the pair distribution at $d$ has a colour of frequency greater than $2/3$, that colour is among the $r$ frequent palette colours. There are at most $3(s-1)$ displacements with $b_d>1/3$. Ignore these and let $u$ be the total number of displacements with no dominant colour above two thirds. The graph of ignored or failed displacements has maximum degree at most $u+3(s-1)$; the displacement sets are symmetric. A greedy independent set in this graph has at least $n/(1+u+3(s-1))$ vertices. All pairs in it have dominant colours among the $r$ frequent colours. There is no monochromatic triangle by the uniform-translation argument above. Therefore

```math
u\ge \frac{n}{R_r(3)}-1-3(s-1).
```

Since $R_r(3)=\exp(O(t))$ and $B\ge\exp(t\log H-O(t))$, the subtraction is negligible for large $H$. This proves the cyclic assertion. More generally, if a proposed distance colouring is *already known* to be triangle-free, the same argument bounds failed agreements at any fixed positive threshold $\gamma$. Use $\beta=\gamma/4$ and disregard the at most $2(s-1)/\gamma$ displacements with $b_d\ge\gamma/2$.

## Linear order

Now specify any ordering on $[0,n-1]$. Use a fixed $\epsilon\in(0,1/3)$ and only distances $1\le d\le L=\lfloor\epsilon n\rfloor$. Let $I_d$ count same-block pairs at distance $d$. At most $2nq_c+I_d$ of the $n-d$ pairs at that distance can have colour $c$. A colour with $q_c<1/6$ cannot dominate above $2/3+\epsilon$ unless $I_d\ge n/9$, since $(2/3)(n-d)-n/3\ge n/9$. We have $\sum I_d\le n(s-1)/2$, so at most $5s$ distances need to be set aside for this reason.

On $[0,L]$, the graph of these distances and the $u$ failed distances in $[1,L]$ has maximum degree at most $2(u+5s)$. All remaining pairs have a dominant colour from the frequent palette colours. There cannot be a monochromatic triangle of such pairs. It would have at least $n-L$ placements by translation inside $[0,n-1]$, whereas the total number of placements with some disagreeing edge is at most $3(1/3-\epsilon)n<n-L$. A surviving placement contradicts the source colouring. Greedy independence and the Ramsey bound now give $u\ge (L+1)/(2R_r(3))-5s-1$, which proves the claim.

The argument uses the actual entropy of the separated palettes at the last stage. It does not assume that palette marginals are perfectly balanced. It excludes a direct rounding with only polynomially sparse exceptional distances. It leaves open whether failures can instead be handled with sufficiently few additional colours, or whether a different family of triangle-free colourings can be rounded.
