# Matching all targets of two finite additive bases

[ProofAtlas rank 374](https://www.proofatlas.ai/open-problems/#problem-erdos-turan-conjecture-on-additive-bases) · [Project discussion](https://github.com/1337isnot1337/solved-conjectures/issues/379) · [Projected decoder obstruction](MIXED-CARRIES.md)

## Statement

Consider the finite encoding question behind the [field-stage proposal](https://github.com/1337isnot1337/solved-conjectures/issues/379#issuecomment-7606709714). Can we choose a representation of each field target so that applying one fixed code to its two operands produces a prescribed distinct cyclic target? Here **the assignment of targets can be chosen**, and each basis can be enlarged inside a bounded union of its translates. Under these conditions there is always such an encoding, regardless of the different group exponents.

For an abelian group write $`r_A(t)`$ for the number of ordered pairs of elements of $`A`$ summing to $`t`$, including the diagonal once.

**Theorem.** Fix $`K\ge1`$. Suppose $`G,H`$ are finite abelian groups of the same odd order $`M`$, and $`A\subseteq G`$, $`B\subseteq H`$ satisfy

```math
 1\le r_A(g),r_B(h)\le K
 \qquad (g\in G,\ h\in H).
```

There is a constant $`C=C(K)`$ with the following property. We can enlarge $`A,B`$ to $`A',B'`$, each contained in at most $`C`$ translates of the corresponding original basis, and find bijections

```math
 E:A'\to B',\qquad F:G\to H
```

such that

```math
 \forall g\in G\quad \exists x,y\in A'\quad
 x+y=g,\qquad E(x)+E(y)=F(g).                                 \qquad (1)
```

Both new ordered representation functions are bounded by $`KC^2`$. Indeed, for each ordered pair of translates one subtracts the shifts from the target and applies the original cap. For sufficiently large $`M`$ depending only on $`K`$, any prescribed partial bijection between the original operands can be retained in $`E`$.

The proof first allows each operand a bounded number of possible images. We match all targets in this relation. We then realize **all** the permitted pair choices using one map on enlarged bases. Opposite shifts on the two operands keep both target sums unchanged.

## 1. A relation of bounded degree

Summing the counts gives $`\sqrt M\le |A|,|B|\le\sqrt{KM}`$. Make two lists of equal length $`n=\max(|A|,|B|)`$ by repeating the elements of the smaller set as evenly as possible. Each element appears at least once and at most $`b=\lceil\sqrt K\rceil`$ times. Each target has between one and $`J=b^2K`$ ordered representations by list indices.

Choose a fixed integer $`D\ge3`$ so that $`\lambda=2\sqrt{D-1}/D\lt 1/J`$. By [Marcus, Spielman and Srivastava, Theorem 1.1](https://arxiv.org/pdf/1505.08010#page=2), a $`D`$-regular bipartite multigraph on the two index lists exists whose normalized adjacency matrix from one side to the other, $`P`$, has all singular values after the first at most $`\lambda`$. The statement follows from the eigenvalue bound on the symmetric block adjacency matrix. For $`n=1`$ use parallel edges. Collapse repetitions and ignore multiple edges to get a relation $`\mathcal R\subseteq A\times B`$ of maximum degree at most $`bD`$.

Join $`g`$ to $`h`$ if some two members $`(a_1,b_1),(a_2,b_2)`$ of $`\mathcal R`$ satisfy $`a_1+a_2=g`$ and $`b_1+b_2=h`$. We show this graph on targets has a perfect matching.

Suppose there are no edges from $`S\subseteq G`$ to $`T\subseteq H`$ with $`|S|+|T|\gt M`$. Let $`X,Y`$ be the ordered index pairs on the two sides whose sums belong to $`S,T`$ respectively, with densities $`x,y`$ among $`n^2`$ pairs. The product transition $`P\otimes P`$ has no entries from $`X`$ to $`Y`$ of positive weight. Its norm on the orthogonal complement of the constants is at most $`\lambda`$, by multiplying singular values. Subtract the means of the two indicators and use Cauchy–Schwarz with normalized counting measure. This gives

```math
 xy\le\lambda\sqrt{x(1-x)y(1-y)}.
```

But $`x\ge |S|/n^2`$, $`y\ge |T|/n^2`$ and

```math
 1-x\le J(M-|S|)/n^2\lt Jy,\qquad
 1-y\le J(M-|T|)/n^2\lt Jx.
```

Both densities are positive, contradicting $`\lambda J\lt1`$. Hall's condition follows by taking $`T`$ to be the complement of the neighborhood of $`S`$ in any hypothetical violation. Let $`F`$ be a perfect matching.

## 2. Opposite shifts with few collisions

Here is the needed elementary packing fact. Fix $`s,K`$. For a set $`A`$ of size at most $`\sqrt{KM}`$ in an odd-order group of size $`M`$, take shifts $`z_1,\ldots,z_s`$. Consider the labeled copies

```math
 A,\qquad A+z_i,\quad A-z_i\qquad(1\le i\le s).
```

For a fixed $`a\in A`$ call $`i`$ bad if either image $`a\pm z_i`$ belongs also to any other labeled copy, including $`A`$ or the copy with the opposite sign at the same index. For sufficiently large $`M`$ one can choose the shifts so that each $`a`$ has at most three bad indices.

Choose the shifts independently and uniformly. Fix $`a`$ and four distinct allegedly bad indices. For each of the four record a witnessing sign and the other labeled copy. Only a bounded number of records are possible for fixed $`s`$. Each record requires four constraints of the form

```math
 \sigma z_i-\tau z_j\in A-a,
```

with signs $`\pm1`$, allowing $`z_0=0`$ for a collision with $`A`$. A loop $`j=i`$ has opposite signs.

View the recorded constraints as edges on the indices, with four distinct nonzero sources. In each connected component with at least two vertices keep a spanning tree. If it has $`v`$ vertices, its $`v-1`$ edges are at least half the number of recorded sources in that component. In a singleton component keep its loop. We thus keep at least two constraints. Root a tree at zero if present, otherwise at an arbitrary vertex. Reveal shifts from the root outward. For each tree edge the conditional chance of success is $`|A|/M`$, since the new variable has coefficient $`\pm1`$. For a singleton loop it is also $`|A|/M`$ because doubling is invertible. The retained constraints have joint probability at most $`(|A|/M)^2`$. The union bound over all choices of $`a`$, indices and records is

```math
 O_s\big(|A|^3/M^2\big)=O_{s,K}(M^{-1/2}).
```

This proves the packing fact. A point at a good index and a given sign uniquely specifies its original label, index and sign among all the copies.

## 3. A single bijection of operands

Partition $`\mathcal R`$ into $`l\le 2bD`$ matchings by greedily coloring its edges. Each edge has fewer than $`2bD`$ neighboring edges. Regard matching $`j`$ as a partial bijection $`e_j:A\to B`$.

Use $`s=13l^2`$ indices, thirteen private indices for each **ordered** pair of colors $`(j,k)`$. Apply the packing fact to $`A`$ and $`B`$ separately with this same index set. Call the shifts $`z_i`$ on the first side and $`w_i`$ on the second.

For each index $`i`$ assigned to $`(j,k)`$ include in $`E`$ the following partial maps:

```math
 a+z_i\mapsto e_j(a)+w_i,\qquad
 a-z_i\mapsto e_k(a)-w_i .
```

In each rule keep only labels in the domain of the indicated matching for which the index is good at both the source and its image. Goodness ensures that the domains for different signed copies are disjoint, and so are their ranges. Within one copy matching edges are injective. We have therefore defined one partial bijection disjoint from the two original bases.

For any two edges $`(a_1,b_1),(a_2,b_2)`$ in the relation, take the thirteen indices for their colors in order. At most twelve indices are bad among the four labels. At a surviving index the two displayed rules simultaneously realize the original sums $`a_1+a_2`$ and $`b_1+b_2`$. This applies even to repeated colors and repeated labels. In particular it applies to witnesses for every matched pair $`g,F(g)`$ in Section 1.

It remains to include the original bases. Add all of $`A`$ and $`B`$ to the constructed domains and ranges respectively. If $`|A|\ne |B|`$, pad the smaller original set to size $`n`$ by unused points from further translates, retaining only as many new points as needed. Indeed, at each step the occupied set has size $`O_K(\sqrt M)`$, so averaging uniform translates gives one with at least half its points fresh for sufficiently large $`M`$. At most $`2b+1`$ further translates suffice. Match these two size-$`n`$ parts arbitrarily, extending the prescribed partial bijection. This completes (1) with at most $`1+2s+2b+1`$ translates per side.

For the bounded remaining orders take $`A'=G`$, $`B'=H`$ and any bijection $`E`$ fixing zero. Use $`F=E`$ and the pair $`(0,g)`$. Increasing $`C(K)`$ to include those orders proves the theorem.

## 4. Consequences and limits

Take $`G=\mathbb F_Q^2`$ and $`H=\mathbb Z/Q^2\mathbb Z`$ with $`Q`$ an odd prime power. Use the three-parabola basis for sufficiently large fields and a cyclic basis from [Ruzsa, *A just basis*, Theorem 1](https://doi.org/10.1007/BF01302934). [Konyagin and Lev, p. 2](https://math.haifa.ac.il/seva/Papers/ErTur.pdf#page=2) record the uniform cyclic consequence and the odd-field bound of Haddad and Helou. The three-parabola calculation in [Astronage, Lemma 2.1](https://hexagonmath.org/pdf/2612.00888v1) uses squares and nonsquares and works over these fields. Thus the number of translates and both caps can be taken independent of the characteristic and extension degree.

The [projected obstruction](MIXED-CARRIES.md) continues to apply with adjusted absolute constants. For each projection, the squared sum of fiber sizes of a subset of $`C`$ translates is at most $`C^2`$ times that for the original set, by Cauchy–Schwarz over translates. The enlarged set contains the original basis. In (1) even the selected pairs have positive proportion among all pairs since $`|A'|^2\le KC^2 M`$. Consequently, for $`Q=p^d`$, the low $`d`$ digits of this bijection of targets cannot be predicted on a fixed positive fraction of targets from any rank-$`d`$ prime-field linear projection with subexponentially many choices in $`d`$. Here the prediction is of the encoded **sum**. The operand bijection can mix both coordinates.

This construction gives no control of sums involving **different** integer stages. Indeed, the cyclic sets can be chosen first. The simultaneous matching condition by itself imposes no restriction on choosing those initial finite bases. Turning unrelated cyclic bases into one asymptotic basis with bounded representation counts is still unresolved. The unrestricted [1941 conjecture, p. 215, (2)](https://old.renyi.hu/~p_erdos/1944-02.pdf#page=5) remains the goal.

## 5. Audit

I checked the distinction between repeated list indices and distinct operands, the product transition on ordered pairs, both Hall inequalities, collisions with the unshifted copy, opposite signs at one index, and a pair using the same relation edge twice. The odd-order hypothesis is used at the loops. The two graphs are different. The matching on targets is chosen before the operand matching is realized by shifts.

[Earlier search record](https://github.com/1337isnot1337/solved-conjectures/issues/379#issuecomment-7717215060) · [Projected argument and sources](MIXED-CARRIES.md#5-checks-and-sources). Further searches for matching additive bases, bounded representations in finite groups, expanders, and compatible lifts did not identify this transfer or a full resolution. This bounded search does not certify priority. The expander theorem, finite bases and Hall's theorem are prior inputs. Written research by OpenAI Codex for Cinna Davis's project, 14 December 2026. No independent review, Lean verification or external refereeing.
