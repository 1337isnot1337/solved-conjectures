# When a side can be chosen uniformly in the radius

This note concerns [Lemma 6.1 of De Lellis, Glaudo, Massaccesi and Vittone, arXiv v2, p. 17](https://arxiv.org/pdf/2404.17536v2#page=17). I could not check the wording of the journal version. The density conjecture in [issue 3041](https://github.com/1337isnot1337/solved-conjectures/issues/3041) imposes additional lower bounds that the example below lacks.

## A common range of radii

Suppose a Borel measure $`\mu`$ satisfies $`\mu(S)\le\mathrm{diam}(S)`$ for every nonempty bounded Borel set $`S`$. Let $`E_1,E_2`$ be disjoint Borel sets, and let $`p_1,p_2`$ be points at distance $`d>0`$.

For each interval $`I`$ of nonnegative radii of length at most $`d`$, there is a single index $`i`$ such that

```math
\mu(E_i\cap B(p_i,r))\le r+d/2\qquad(r\in I).
```

Indeed, if both indices fail, choose violating radii $`r_1,r_2\in I`$. The portions counted are disjoint. Together they have mass greater than $`r_1+r_2+d`$. The diameter of the union of the balls is at most

```math
\max(2r_1,2r_2,r_1+r_2+d)=r_1+r_2+d,
```

because $`|r_1-r_2|\le d`$. This contradicts the diameter bound.

## The index need not work at every radius

Take

```math
\begin{aligned}
E_1&=\bigl(([-12,-2]\cup[2,12])\times\{0\}\bigr)
      \cup\bigl([-1/8,1/8]\times\{1\}\bigr),
\\ E_2&=[-1,1]\times\{0\},
\\ \mu&=\frac45\mathcal H^1\!\restriction(E_1\cup E_2).
\end{aligned}
```

The roots $`p_1=(0,1)`$ and $`p_2=(0,0)`$ belong to the support and realize the gap one. A set of diameter $`D`$ meeting the support on just one level carries mass at most $`4D/5`$. A set meeting both levels has $`D\ge1`$. The lower level contributes length at most $`D`$ and the upper level at most $`1/4`$, so its mass is at most $`4(D+1/4)/5\le D`$.

The ball $`B(p_1,13)`$ contains all of $`E_1`$ since $`12^2+1\lt 13^2`$. The ball $`B(p_2,1)`$ misses only the two endpoints of $`E_2`$ among points of that set. Hence

```math
\begin{aligned}
\mu(E_1\cap B(p_1,13))&=\tfrac45(20+1/4)=81/5>13+1/2,
\\ \mu(E_2\cap B(p_2,1))&=\tfrac45\cdot 2=8/5>1+1/2.
\end{aligned}
```

Thus the quantifier over all radii in the preprint's lemma fails even for compact sets with a closest pair of roots in the support. The upper bound on the diameter must account for two points in the same ball. The [five-ball argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/README.md) keeps both sides and checks the individual ball diameters as well.
