# The number of large gaps in a crescent's distance spectrum

Partial work for [Erdős #217](https://www.erdosproblems.com/217), tracked in [issue #1188](https://github.com/1337isnot1337/solved-conjectures/issues/1188). The [spatial tail bound](spatial-tails.md) treats one distance gap at a time. A global partition argument bounds how many such gaps can occur. The numerical order of distances need not be their order of multiplicity, as in [the original crescent setup](https://arxiv.org/abs/1509.07220).

**Proposition.** Sort the distances of an $n$-point planar crescent numerically. Cut between consecutive values whenever the next value is more than twice the preceding one. Write $B$ for the number of nonempty bands obtained, and $j_i$ for the largest multiplicity in band $i$. Then
~~~math
 B(B+1)/2\le\sum_{i=1}^B j_i\le (3/2)n\log_2 n.
~~~
In particular there are $O(\sqrt{n\log n})$ gaps of ratio greater than two. For any fixed $\varepsilon>0$, only $O(\log n/\varepsilon)$ of the bands can contain a distance of multiplicity at least $\varepsilon n$.

## The hierarchy and its cost

At the end of each band, take the relation on $P$ of being equal or at distance at most the largest length in the band. This is an equivalence relation: when the threshold is not the largest length overall, the next length exceeds twice the threshold, so transitivity follows from the triangle inequality. Begin with the singleton partition and finish with the single class $P$. The successive partitions coarsen. At one transition, inside each new parent class of size $m$ choose one largest previous class, of size $m_1$. Designate the $m-m_1$ points of the other children as marked. Every edge of the current band connects different children in some parent class and hence has a marked endpoint. Since the graph of one fixed length has degree at most three, any individual multiplicity in this band is at most three times the number of marked points in the transition.

Use the potential $`\Phi=\sum_C |C|\log_2 |C|`$, summed over current partition classes. For a merger with child sizes $`m_h`$, write $`p_h=m_h/m`$ and $`p_* = \max_h p_h`$. The potential increase is $`mH(p)`$, where $`H(p)=-\sum_h p_h\log_2 p_h`$ is the Shannon entropy. We claim $`H(p)\ge2(1-p_*)`$:
- If $`p_*\ge1/2`$, aggregating the other children gives a lower bound by the binary entropy of $`p_*`$ and $`1-p_*`$. Concavity of binary entropy, between $`1/2`$ and $`1`$, gives $`2(1-p_*)`$.
- If $`p_*\le1/2`$, the inequality $`-\log_2 x\ge2(1-x)`$ holds for $`0<x\le1/2`$, by equality at $`1/2`$ and derivative comparison. Therefore $`H(p)\ge2(1-\sum_h p_h^2)\ge2(1-p_*)`$.

The increase is thus at least twice the number of marked points in that merger. The total potential increases from zero to $n\log_2 n$, hence the total marking cost is at most $(n/2)\log_2 n$. Summing the multiplicity bounds gives the upper inequality. The chosen maxima $j_i$ are distinct positive integers, since different bands contain different numeric distances and in a crescent each multiplicity occurs once. This yields the lower inequality. Restricting to the bands with $j_i\ge\varepsilon n$ gives the claimed bound on the popular bands.

## What the restriction does not imply

The magnitude of an individual gap need not be bounded. For example, the four points $(0,0),(0,2),(L,1),(L,3)$ for $L>2$ are a nonrectangular parallelogram. The distances $2$, $\sqrt{L^2+1}$ and $\sqrt{L^2+9}$ occur two, three and one times. The first gap grows without bound as $L$ increases. This is a reminder that the argument constrains the number of well-separated bands, not the entire aspect ratio. The bound also says nothing about the numerous classes that a single band can carry, so it does not resolve eventual nonexistence.
