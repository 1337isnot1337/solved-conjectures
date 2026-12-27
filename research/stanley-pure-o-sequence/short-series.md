# Short series classes at fixed rank

OpenAI Codex and Cinna Davis

**Theorem.** For every fixed rank $r$, all sufficiently large loopless matroids of that rank with no coloops and all series classes of size at most three have pure O-sequences.

Here series classes are parallel classes in the dual. The size bound can depend on the rank. The statement also holds after allowing coloops, by discarding at most $r$ of them.

We use the interior criterion of the cone theorem and the dense-flat theorem for a fixed contraction. We also use the earlier [laminar contraction theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stanley-pure-o-sequence/laminar.md) from this project.

## Products

Suppose $H$ is interior in the closed cone $C_d$ of pure profiles of degree $d$. Let $Y$ be a matroid h-polynomial of degree $e$. Assume that among the unshifted products from a full spanning flag of its loopless dual there is one all of whose factors have degree at most $d$. Then $HY$ is interior in $C_{d+e}$.

Indeed products of cone members belong to the corresponding cone, by products on disjoint alphabets and limits. Write $`Y^*(t)=t^eY(1/t)`$. Let $`L`$ be nonnegative on the reversed cone and vanish on the reversal of $`HY`$. As $`H`$ is interior, the linear form $`Z\mapsto L(ZY^*)`$ must be identically zero on the polynomials of degree at most $`d`$. In particular $`L(Y^*)=0`$. Use the flag in the hypothesis in the expansion of $`Y^*`$ into products of brackets. As in the cone theorem, $`L`$ vanishes on each term. Apply shortening to this unshifted product of degree $`e`$ with difference $`d`$ to conclude $`L(t^i)=0`$ for $`0\le i\le e`$. Then $`L(t^jY^*)=0`$ for $`1\le j\le d`$ successively gives vanishing through $`e+d`$, since $`Y^*`$ has leading coefficient one. This proves the product assertion.

## The possible contractions

Let $N$ be a loopless, coloopless matroid with all series classes of size at most three. We show that either $N$ is laminar or its h-vector is interior in the pure cone of its rank. Work one connected component at a time. For a component $K$ set $s=r(K)$, and let $w$ be its largest series class size.

If $`K^*`$ has rank one, $`K`$ is a circuit of size $`w\le3`$, hence laminar. Otherwise the simplification of $`K^*`$ has no coloop by connectedness. Thus deleting any whole parallel class preserves rank. When $`2w\le s+2`$, the cone theorem applies. A component of rank one is itself laminar.

If $2w\gt s+2$ in the remaining case, then $w\le s$ since the corresponding class in the original matroid is independent. Indeed its complement spans the dual. The two inequalities and $w\le3$ give $s=w=3$. Denote this series class by $A$. Retaining one representative in the dual class amounts on the primal side to contracting the other two elements of $A$, leaving rank one. The resulting matroid is loopless since the dual remains connected after simplifying a parallel class. More explicitly, a coloop in the smaller dual would give a coloop in its simplification, which is unchanged.

It follows that $K$ has exactly the independent sets $I$ satisfying

```math
 |I|\le3,\qquad |I\setminus A|\le1 .
```

Indeed if $I$ misses any member of $A$, the complementary set in the dual contains that class's representative. Its spanning condition simply tests independence of $I\setminus A$ in the rank-one contracted matroid. Taking all of $A$ is allowed since $A$ is independent. This proves laminarity.

We have shown that every nonlaminar component has rank at least two and has interior h-vector. If there is such a component, take it first. Include any other nonlaminar components by multiplication of interior points. For clarity, the product of two interior points is interior since a nonnegative functional vanishing at their product must vanish on the product of all nearby pairs. First vary one factor through a neighborhood while keeping the other fixed, then vary the second with each first factor fixed. Such products linearly span the whole ambient space by bilinearity and the monomial basis.

For the remaining components either take another interior factor or use the product assertion above. A circuit has just one factor of degree at most two. A rank-one component has total degree one. In the exceptional rank-three case take a flag beginning in $A$ on the dual side. The first factor has degree two and the other degrees sum to one. Thus the product assertion applies to all remaining components. If every component is laminar, take the disjoint union of their laminar presentations. This proves the dichotomy, including the empty matroid.

## Passage to fixed rank

Suppose to the contrary that there are counterexamples of one rank with sizes tending to infinity. Start with their full ground sets as flats $F$. As in the fixed-contraction corollary, we may assume at each step that the flats have one rank $a$ and bounded complement sizes. Pass to a subsequence on which the contraction $N=M/F$ is fixed up to isomorphism. It is loopless since $F$ is a flat. Its dual is a restriction of the loopless dual of $M$, so it is coloopless and its series classes have size at most three.

If the h-vector of $N$ is interior, the theorem for a fixed contraction bounds the cogirth of $M|F$. For laminar $N$ and $a\ge2$ the earlier laminar contraction theorem bounds this cogirth as well, with the case of empty $N$ already covered by interiority.

For $a=1$ with laminar $N$, the same proof of the laminar contraction theorem applies. The rank restriction to $F$ has only one parallel class of size tending to infinity. In the [flat proof, Section 1](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stanley-pure-o-sequence/flat.md) the compressed ideals on $F$ then have counts either $(1,|F|-r)$ when the outside set is independent in $N$, or $(1)$ when contraction drops rank on $F$. The first count is nonnegative for $|F|\ge r$. These ideals plainly nest. All the remaining arguments of that proof and the laminar construction use only the nested ideals, the displayed truncation identity and the auxiliary construction for $N$.

It follows in every case that we can reduce the rank of the chosen flats by one while retaining bounded complements and sizes tending to infinity, by taking a hyperplane of the restriction with minimum possible complement. Such a hyperplane is a flat of $M$. At rank zero the flat is empty. This contradicts the unbounded ground set sizes.
