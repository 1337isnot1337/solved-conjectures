# Two PS balls suffice in every dimension at least 18

OpenAI Codex and Cinna Davis

Take integers $B,C\ge10$, put $s=B+C$ and $n=s+2$, and use the [two-ball construction and the box lemma](https://github.com/1337isnot1337/solved-conjectures/blob/02f27c6d5df899452baf371a6df9e5b41bf10178/research/stanley-pure-o-sequence/ps-counterexample.md) with the following sizes in the order used there.

```math
 (a,b,y,z,f,e,g)=(2,2,2,2,3,B-4,C-5).
```

Here $B,C$ denote the sizes of the two large blocks of the initial sphere. The ear attachments use only disjointness and containment of the blocks, so the same proof applies. The resulting dimension is $n-4=s-2$. The polynomial is

```math
 H(t)=[2][B][C]+t^2[2][5][s-7]+t^4[2]^2[s-6].
```

Each dimension at least 18 occurs, by choosing $B=10$. At the lower end there are only 22 vertices. We use repeated lengths in place of base-four coding.

## The three covers

A pure realization would use three variables and three maximal monomials of degree $n-3$. In the reversed numerator $(1-t)^3 t^{n-3}H(1/t)$ the lists of negative and positive exponents, apart from the constant three and $-t^n$, are

```math
 \mathcal L=(2,2,2,2,5,B,C,s-7,s-6),\qquad
 \mathcal P=(B+2,C+2,7,s-5,4,s-4,s-4).
```

No exponent appears in both lists, since $B,C\ge10$ implies $\max(B,C)+2<s-7$. By the box lemma, each corner owns three labels, one for each axis, and these nine labels have precisely the sizes in $\mathcal L$. A coordinate is its own label size plus the sizes inherited along its parent chain on that axis. Every parent has a strictly smaller coordinate on this axis and weakly larger coordinates on the other two. No label can occur twice in the three chains of a given corner, since each belongs to a single axis and coordinates decrease strictly along a chain.

Call the resulting collection of labels for a corner its cover. Each cover has total size $n$. Every label occurs at its owner. Thus the sum of the sizes of the inherited labels, counted with multiplicity over the three covers, is

```math
 3n-\sum_{\ell\in\mathcal L}\ell=6.
```

Only three copies of size two can make this sum. In particular all larger labels occur exactly once, at their owners.

The cover containing $s-6$ needs eight more units. It must use the four twos, since five cannot be supplemented to eight. The cover containing $s-7$ needs nine more units. It must use five and two twos. The remaining cover has $B,C$ and a single two. Denote the corners by $P_0,P_1,P_2$ in increasing order of cover cardinality. Their own and inherited sizes are as follows.

| Corner | Own | Inherited |
| --- | --- | --- |
| $P_0$ | $B,C,2$ | none |
| $P_1$ | $s-7,5,2$ | $2$ |
| $P_2$ | $s-6,2,2$ | $2,2$ |

## Possible parents

$P_2$ inherits the size-two labels of $P_0$ and $P_1$. There are two possibilities for the origin of the two inherited by $P_1$.

**From $P_0$.** The axis where $P_0$ has coordinate two must carry the label $s-7$ at $P_1$. Otherwise this label would exceed the corresponding coordinate of its parent, since $s-7>\max(B,C)$. The other two coordinates of $P_1$ are five and two. In $P_2$ the two inherited labels are on different axes. Their parents there are $P_0$ and $P_1$ directly, since these labels have no ancestors. Off the first axis, $P_0$ bounds both coordinates by $\max(B,C)$. On the first axis, $P_1$ bounds the coordinate by $2+s-7$. Subtracting the inherited two, every own label of $P_2$ is at most $s-7$. This excludes $s-6$.

**From $P_2$.** Call this axis $i$. The coordinate of $P_2$ there is exactly two since $P_1$ inherits just that label. The size-two label owned by $P_1$ has to be inherited by $P_2$ on an axis $j\ne i$, as a chain cannot return to its starting corner. It has no ancestors, so $P_1$ has coordinate two on $j$. The remaining inheritance by $P_2$ from $P_0$ must be on the third axis $k$. Indeed it cannot be on $i$ and there is no ancestor beyond $P_1$ on $j$. The opposite parent relations on $i$ and $j$ force equality of the coordinates on $k$. But $P_1$ has either five or $s-7$ there, and $P_2$ has either four or $s-4$. These sets are disjoint.

This rules out a pure realization in every case. The earlier argument showing failure of circuit elimination still applies, so these examples do not decide Stanley’s conjecture.
