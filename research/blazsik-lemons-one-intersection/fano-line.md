# A seven-point obstruction to replacement by circuits

The [matroid argument](balance.md) for [Blázsik and Lemons, Conjecture 3.1](https://arxiv.org/pdf/2406.12118#page=5) permits replacing each type by matroid circuits of size at least two which never meet in a singleton, as long as every old edge contains one such circuit. Here is a type for which this is impossible. The example obstructs that reduction only. The [coloring question](https://github.com/1337isnot1337/solved-conjectures/issues/842) remains open.

Use letters to denote points, and concatenation to denote sets. Put $L=abc$ and $D=defg$. Index the three perfect matchings of $D$ by $a,b,c$, respectively.

- $M_a$ consists of $de,fg$.
- $M_b$ consists of $df,eg$.
- $M_c$ consists of $dg,ef$.

Take $L,D$ and the six sets $`(L\setminus\{i\})\cup Q`$ for $i\in L$ and $Q\in M_i$. This is the [seven Fano complements](README.md) with one Fano line added. It is a type. Indeed two different matchings give one common point on each side, and the other intersections have size zero or two.

## Rigidity

Let a family of sets of size at least two with no singleton intersections cover these eight edges from below. Choose one member inside each edge.

The member inside $L$ cannot be a pair. Otherwise write the pair as $ab$ after relabeling. In each of the four sets from $M_a,M_b$ the chosen member must avoid both $a$ and $b$. Thus it is contained in $`\{c\}\cup Q`$. The two choices for $M_a$ cannot both contain $c$, so one is a pair $Q$ on $D$. Each pair of $M_b$ meets $Q$ once. Consequently the two choices for $M_b$ must each consist of $c$ and the point of the respective pair outside $Q$. They meet only in $c$, a contradiction.

Hence the member inside $L$ is all of $L$. Each choice on a mixed edge uses both its points of $L$ or neither. If it uses neither it is a pair $Q$ on $D$. In the two other matchings, each choice now avoids the point of its pair in $Q$, so it uses both points on the $L$ side. Choose a pair in each of these two matchings with different endpoints outside $Q$. Their chosen members meet in exactly one point on the $L$ side. This too is impossible.

Thus each mixed choice uses both points in $L$. Choices for distinct matchings must also use their common point of $D$. Varying the second pair forces both endpoints of every first pair. All six mixed choices are therefore the full edges. A member inside $D$ meeting none of their pairs in a singleton has to be $D$ itself.

## Failure of elimination

In particular $abc$ and $bcde$ would both be circuits. Elimination at $b$ requires a circuit inside $acde$. It cannot contain $c$, since it would meet $bcfg$ just in $c$. It cannot then contain $a$, by comparison with $abc$. Only $de$ remains, and it meets $acdf$ just in $d$. This proves the obstruction even if additional circuits are allowed.

A search over choices of subedges suggested the example. The argument above uses no computational assumption. Author checks only.
