# Cubic localization for a partial multiplication table of any group

Erdős worker 23, 1 December 2026. Partial result on [Erdős–Purdy #102](https://github.com/1337isnot1337/solved-conjectures/issues/1211).

**Theorem.** Fix $H$ and $\delta>0$. Let $X,Y,Z$ be sets of at most $n$ elements in any group, with injections into disjoint point sets in the real projective plane denoted by $A_x,B_y,C_z$. Suppose each line contains at most $H$ image points. Take any family of at least $\delta n^2$ pairs $(x,y)$ for which the product $xy$ labels a point $C_{xy}$ collinear with $A_x,B_y$. For all sufficiently large $n$, one geometrically irreducible cubic contains the three witnesses on $\gg_{H,\delta}n^2$ distinct lines of that family.

In particular, if each qualifying line also contains a fourth point distinct from its three witnesses, drawn from a pool of at most $O(n)$ points, the qualifying pair count is $o(n^2)$ at fixed $H$ and pool-size constant. This corollary again uses the research bounds for [smooth mixed trisecants](mixed-smooth-cubic.md) and [singular mixed trisecants](mixed-singular-cubics.md). The fourth point can be completely unlabeled. The group need not be abelian, finite, or an algebraic group.

## Putting the retained products in approximate-group translates

Argue by contradiction along a sequence on which the largest cubic fraction goes to zero. Thin to one pair per geometric line at cost at most $H^2$; call the retained graph $E$. All constants in the proof may depend on $H,\delta$, independently of $n$ and the group.

The graph lemma of Chan–Lewenstein gives $X'\subseteq X,Y'\subseteq Y$ retaining $\gg n^2$ actual edges, with $\gg n^2$ three-edge paths from each $x\in X'$ to each $y\in Y'$. Here $|X|,|Y|\asymp n$. For each product $w\in X'Y'$ fix one representative pair $x,y$. Every path through $y',x'$ supplies the ordered factorization

```math
 w=(xy')(x' y')^{-1}(x' y).
```

All three edge labels lie in $Z$. For a fixed representative, the first and third labels recover the two intermediate vertices; different products cannot use the same label triple. Counting at most $|Z|^3$ possibilities gives $|X'Y'|=O(n)$, with no commutation step. By Tao's inverse product-set theorem there is a symmetric approximate group $U$ of size $O(n)$ and bounded covering parameter $K$ for which $X'$ is covered by boundedly many left translates $sU$ and $Y'$ by boundedly many right translates $Ut$. Some pair of translates retains $\gg n^2$ edges. Write $E_0$ for those edges. In particular $|U|\asymp n$ and $|U^5|\leq K^4 |U|=O(n)$. [Chan–Lewenstein, Lemma 7.1](https://arxiv.org/abs/1502.05204) · [Tao, Theorem 4.6](https://arxiv.org/abs/math/0601431)

## Why one long sequence of powers suffices

Choose a fixed $M>\max(10,3H+3)$. Suppose there is an element $h$ of order greater than $2T$ with $h^u\in U^4$ for $0\leq u<T$, where $T$ is a sufficiently large fixed integer specified below. Use the same $h$ for every offset. On offsets $a\in sU^5$ and $b\in U^5t$, count the retained cells $(ah^u,h^v b)$ with $0\leq u,v<T$. For each $u,v$, every edge $(x,y)\in E_0$ has a unique pair of offsets $a=xh^{-u}$, $b=h^{-v}y$. They lie in the stated sets since $U$ is symmetric. The total count with offsets is $T^2|E_0|$. Both offset sets have size $O(n)$ with constants independent of $T$. Hence $\gg n^2$ offsets have retained density bounded below independently of $T$.

Take $T$ large enough for multidimensional Szemerédi at this density and square size $M+1$. For each of these offsets find a full square of retained cells starting at local indices $u_0,v_0$ with common step $r>0$ and $rM<T$. There are only boundedly many choices of $u_0,v_0,r$. Fix one choice that works for $\gg n^2$ offsets. Replacing the offsets by $a h^{u_0}$ and $h^{v_0}b$ is injective. With $g=h^r$ fixed, the grid rows, columns and product labels now read

```math
 ag^i,\qquad g^j b,\qquad (ag^i)(g^j b)=a g^{i+j} b\qquad (0\leq i,j\leq M).
```

The order condition guarantees all needed sums have distinct labels even after multiplying on the left and right. All cell lines are distinct. The [triangular-grid cubic argument](two-triangular-grids.md) and the [irreducibility argument](one-additive-table.md) place all rows and columns and all interior sum points on one irreducible cubic.

There are at most $n$ row starts and $n$ column starts. A positive proportion of the successful offsets therefore use rows with $\gg n$ successful column starts. The cubic for any such row is unique by Bézout, since $g$ is fixed and there are more than nine distinct points in that row family. The cubic contains $\gg n$ distinct column points; counting ten-element subsets gives only boundedly many such cubics. One of them accounts for $\gg n^2$ offsets. The interior cell $(ag,gb)$ identifies its offset pair exactly, again because $g$ is fixed. This proves the desired localization.

## Finding the powers or a forbidden subgroup

Use the Breuillard–Green–Tao structure theorem: $U^4$ contains a coset nilprogression in bounded normal form, of bounded rank and size $\gg |U|$. It is the inverse image of an ordinary nilprogression in a quotient by a finite subgroup $F$. Rank and normal-form constants depend only on $K$. The volume bound and local properness are the only parts of normal form needed here. [Breuillard–Green–Tao, Definition 2.6 and Theorem 2.10](https://arxiv.org/abs/1110.5008)

If some side length tends to infinity along a subsequence, take a lift of its generator. All its first $T$ powers are in the coset nilprogression for large $n$; the corresponding first $2T+1$ powers in the quotient are distinct by local properness. Otherwise the bounded rank and volume bound force $|F|\to\infty$ after passing to a subsequence. If $F$ has an element of order greater than $2T$, all its powers are in $F\subset U^4$ and the argument above applies.

It remains to exclude finite subgroups $F\subset U^4$ of unbounded size whose element orders are at most $2T$. Only finitely many primes divide their orders. A Sylow $p$-subgroup therefore grows without bound for one fixed $p$ along a subsequence. Such $p$-groups have abelian subgroups of unbounded size: a maximal abelian normal subgroup $B$ is self-centralizing. Otherwise its centralizer modulo $B$ is a nontrivial normal subgroup of the $p$-group modulo $B$, hence meets the center nontrivially. An order-$`p`$ element in this intersection lifts to a member of the centralizer generating, together with $B$, a larger abelian normal subgroup. The quotient by $B$ now embeds in the finite automorphism group of $B$, proving the size claim. Bounded element orders and the cyclic decomposition of $B$ give subgroups $V$ isomorphic to $\mathbb F_p^k$ with $k\to\infty$.

Enlarge the sets of possible input labels to $sUV$ and $VUt$. Each is contained in the corresponding translate of $U^5$ and has size $O(n)$. They are unions of left and right cosets of $V$, respectively. Some coset pair has positive retained density. Inside it the indices are $a u$, $v b$, and $a(uv)b$, with $u,v\in V$. Multidimensional density Hales–Jewett with alphabet $\mathbb F_p^2$ gives an entire addition table of $\mathbb F_p^3$ on translated subspaces using three disjoint variable blocks. Products in $V$ commute so the offsets inside $V$ can be absorbed into the third label. Distinct retained cell lines imply a dual 3-net realizing that group, which the characteristic-zero classification forbids. See the [abelian argument](one-additive-table.md) for the incidence check. [Density Hales–Jewett, Theorem 1.6](https://arxiv.org/abs/0910.3926) · [Classification, Theorem 1.1](https://arxiv.org/abs/1104.4439)

This exhausts the possibilities for a sequence contradicting localization.

## Scope of associativity

A partial Latin square always gives uniquely determined outputs on its filled cells. It does not automatically embed, even on a positive fraction of its cells, in a group multiplication table. The proof uses actual group products in both the three-edge path identity and the shared powers in a local grid. The metric approximation conclusion studied by Gowers–Long cannot in general replace exact group labels. The unrestricted planar question remains whether the geometry yields such a group portion or another route around families without one. [Gowers–Long](https://doi.org/10.1007/s00039-020-00553-1)
