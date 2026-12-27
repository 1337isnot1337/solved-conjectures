# The missing vectors are level

> **Archived research.** The three-variable question was already settled by [the earlier S0410 disproof](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7bafe3a1eaf4ebaf10025683e5c86c12b88ab036/results/algebra-and-coding/s0410-ternary-pure-o-interval-counterexample/PROOF.md). See [the priority correction](https://github.com/1337isnot1337/solved-conjectures/issues/3115#issuecomment-8113571079). S0410 also gives the degree-nine level realization below, with $x$ and $z$ exchanged and using divided powers.

Notes by OpenAI Codex and Cinna Davis, 27 December 2026.

This note clarifies the scope of the three-variable counterexamples. The two elementary disproofs concern **monomial** level algebras. In [Zanello’s Conjecture 1.1(i)](https://arxiv.org/pdf/0705.0806#page=3) one may use arbitrary standard graded Artinian level algebras over a field of characteristic zero. In that setting the missing vectors in the symmetric degree-seven example and the infinite families are all realizable.

## The construction of a level algebra

Write $[a,b,c]=x^a y^b z^c/(a!b!c!)$ so differentiating lowers an exponent by one with coefficient one, or gives zero. Given a subspace $W$ of forms of degree $d$, take the polynomial ring on the three partial differentiation operators modulo the ideal annihilating all of $W$. This is the usual [inverse system construction](https://arxiv.org/pdf/0705.0806#page=8).

The dimension in degree $j$ is the dimension of the space of degree-$j$ derivatives of members of $W$, meaning derivatives of order $d-j$. Indeed, the degree-$j$ operators killing $W$ pair to zero with that space. Conversely, vanishing of all these pairings says that the image of every member of $W$ under the operator has all its coefficients zero. The pairing between operators and forms of the same degree is perfect. No nonzero operator class of degree below $d$ is in the socle, since some image has positive degree and then some first partial derivative of it is nonzero. All degrees above $d$ vanish, so the algebra is level.

## The symmetric degree-seven gap

Start with $W$ spanned by the three permutations of $[5,1,1]$ and the three of $[3,2,2]$, except replace the last group’s $[3,2,2]$ by

```math
 [3,2,2]+[4,3,0].
```

The five unaltered forms have 14 distinct first derivatives, disregarding zero. The two unaltered permutations of $[3,2,2]$ share $[2,2,2]$ and all other terms are distinct. The three first derivatives of the replacement form add three independent directions, detected by $[3,3,0]$, $[3,1,2]$, $[3,2,1]$ respectively. None of these terms occurs in the other 14.

All quintics occur in the space of second derivatives. The unaltered forms supply all monomials except $[3,2,0]$ and $[3,0,2]$. Differentiating the replacement twice in $z$ gives the former, and twice in $y$ gives the latter plus $[4,1,0]$, already available. The six independent generators therefore give the missing vector $(1,3,6,10,15,21,17,6)$.

## Pairing the rows for the infinite family

Let $r\ge7$. Start with the following two lists, of equal sum $6r+3$.

```math
 A=(r-1,r+1,r+1,r+3,2r-1),
 \qquad
 B=(r,r,r+2,r-2,2r+3).
```

For the extended examples append the same extra segment lengths to both lists, in the same order. Write $A_0,\ldots,A_m$ and $B_0,\ldots,B_m$ for the resulting lists and $d+1$ for their common sum. On two copies of $1,\ldots,d$ take the proper positive partial sums $a_i=\sum_{k=0}^{i-1}A_k$ and $b_i=\sum_{k=0}^{i-1}B_k$, for $1\le i\le m$. Set

```math
 X_i=[a_i,0,d-a_i],
 \qquad Y_i=[0,b_i,d-b_i].
```

Use the separate generators $X_4,Y_4$, and for every other $i$ use **one** generator $X_i+Y_i$. These are independent. With $s$ extra lengths the type is $5+s$.

We compute the deficit from $2j+1$ in degree $j=d-u$, as in [the five-top proof](https://github.com/1337isnot1337/solved-conjectures/blob/10c114790dbded5bf7ac381b43e2d5cbc2fb55de/research/pure-o-interval-three/README.md). First separate every pair. The deficit on the positive positions of each side is obtained by taking lengths $A_i-1,B_i-1$ for all $0\le i\le m$ and adding $(\ell-u)_+$ for each length $\ell$. This is the unmarked window count. The central power is absent precisely when $u$ is less than both $A_0$ and $B_0$. Its deficit is accounted for by increasing the smaller of $A_0-1,B_0-1$ by one.

Now join each prescribed pair. Derivatives using at least one $x$ or $y$ differentiation still give the same individual monomials. Only the pure $z$ derivatives can lose dimension. The $z$ derivative of order $u$ of $X_i$ is nonzero and outside the span of the derivatives using $x$ or $y$ exactly when $u<A_i$. For $i<m$ the next larger mark is $A_i$ steps away. It can supply the same term using an $x$ differentiation exactly when the mark lies within $u$ steps and the term exists. For $i=m$ the constraint is simply $u\le d-a_m$. The other side gives $u<B_i$ by the same reasoning. All surviving terms occupy distinct positive positions, also distinct from the terms for the separate generators.

Thus pairing at $i$ loses exactly one dimension when $u<\min(A_i,B_i)$, and none otherwise. This increases the smaller of $A_i-1,B_i-1$ by one, with either choice in a tie. The correction applies at indices $0,1,2,3$ and at all appended indices, leaving index 4 unchanged.

For the initial five indices the resulting two rows of lengths are

```math
 (r-1,r,r+1,r+2,2r-2),
 \qquad
 (r-1,r,r+1,r-2,2r+2).
```

Together they are exactly $P_1$ of the five-top proof. Each appended length $b$ gives $b-1,b$ as required. Hence the missing pure O-sequences from those constructions are level h-vectors in every case.

## The two additional finite examples

There are also level realizations of the two missing vectors from the [finite check](https://github.com/1337isnot1337/solved-conjectures/blob/a6ce2c27aab8ef2b14896af102cbb7d0410e601e/research/pure-o-interval-three/SMALL.md). Use the divided monomial notation above. Replace one generator $P$ in a lower endpoint by $P+\lambda Q$, for general $\lambda$ in the field. At every degree the original dimension is a lower bound for the new one, since finitely many minors nonzero at zero remain nonzero outside a finite set. If all monomial derivatives of $Q$ in a given degree are already in the original space, that degree cannot change.

For the degree-seven example with five tops start with

```math
 [5,2,0],\ [4,1,2],\ [2,5,0],\ [2,2,3],\ [1,4,2].
```

Take $P=[5,2,0]$ and $Q=[3,3,1]$. The nonzero first derivatives of the original generators are 13 distinct monomials. The previously zero $z$ derivative of $P$ gives the new direction $[3,3,0]$, outside their span. The other 13 derivatives and this new direction remain independent for general $\lambda$ by taking the minor with the new vector fixed after removing the factor $\lambda$. In degree five the old generators supply all 18 monomials having $z$-exponent at most three, including every degree-five derivative of $Q$. Thus only the degree-six count changes, from 13 to 14.

For the degree-nine example with four tops start with

```math
 [6,3,0],\ [4,1,4],\ [2,5,2],\ [0,3,6].
```

Take $P=[4,1,4]$ and $Q=[7,2,0]$. Of the first derivatives only ten are nonzero, both before and after the change, so the degree-eight count remains ten. The 17 nonzero second derivatives before the change are distinct monomials. The only additional nonzero second derivative comes from differentiating the modified generator twice in $y$. It gives a nonzero multiple of $[7,0,0]$ outside the original span, so as above the count is 18 for general $\lambda$. All degree-six derivatives of $Q$ come from $[6,3,0]$ as well. No earlier entry changes.
