# Prefix concentration and forced comparisons on a single ray

[Signed problem](README.md) · [Earlier split-tail test](SPLIT-TAILS.md) · [Issue #810](https://github.com/1337isnot1337/solved-conjectures/issues/810)

Consider a listing of all nonnegative integers, each used once. We can take either ray of a signed listing in [Erdős problem 195](https://www.erdosproblems.com/195), in its original occurrence order, using $`x\mapsto-1-x`$ on the negative ray. An ordered four-term progression is a subsequence whose values form an arithmetic progression of nonzero difference. In fact the argument on a ray uses only positive differences.

## Results

For a prefix of length $n$ let $S$ be its support. If $`a\prec x`$ are already listed, with $`a\lt x`$, set

```math
 c=2x-a,\qquad d=3x-2a .
```

If both $`c,d`$ are unlisted, any avoiding continuation must put $d$ before $c$. Call this a required comparison. The first differing binary digit, reading from the least significant end, splits $`a,x`$ and also $`c,d`$. In the residue class modulo $`2^j`$ where they first split into two children modulo $`2^{j+1}`$, the requirement gives priority to the child of $x$. The integer $j$ is the depth of this node, with both children considered as sets of integers. In particular, requiring opposite priorities means requiring two different comparisons, each pointing to a different child as the one to be listed first.

**Concentration.** Suppose that along an unbounded sequence of prefix lengths every node can choose a child so that all required comparisons there give priority to that child. The choices can depend on the prefix. Then for each fixed $k$, all but $`o(n)`$ of the first $n$ entries lie in one residue class modulo $`2^k`$, possibly different at different prefixes. In particular for every fixed $`C>0`$,

```math
 \#(S\cap[0,Cn])=o(n).
```

This conclusion still holds if deleting $`o(n)`$ **unlisted** integers from consideration suffices to make the comparisons consistent. The comparison hypothesis is necessary for a binary residue order on the unused part of the ray. It does not prescribe how the two rays are merged.

**Forced comparisons in both directions.** Fix $`C>0`$ and $`\delta>0`$. There are a finite depth bound, a finite set of possible anchors $a$, and $`\eta>0`$ depending only on $`C,\delta`$, with the following property for every sufficiently long prefix of the listing. If

```math
 \#(S\cap[0,Cn])\ge\delta n,
```

some node within that depth bound has two families of required comparisons. Each family uses a single anchor from the finite set and has at least $`\eta n`$ comparisons. One family gives priority to one child and the other family to the other child. All the unlisted endpoints can be chosen pairwise distinct, even across the two families. The threshold for sufficiently long depends on the listing.

In particular, if a signed avoiding permutation has bounded multiplicative lag even just within each sign, this conclusion applies on **each** ray at every sufficiently long ray prefix. Indeed, suppose an earlier magnitude is at most $L$ times any later magnitude plus $K$. Among the first $n+1$ possible magnitudes of that sign at least one is unlisted after $n$ entries. Thus all $n$ entries have magnitude at most $`L(n+1)+K`$. No absolute bound on $L$ is needed.

## Counting in a residue class

Fix a number $D$ of levels to examine. At every node of depth less than $D$, choose a preferred child $P$ and call its sibling $N$. These letters are local to the node. Write $`M(U)=\#(S\cap U)`$ for any residue class $U$. Use the anchors $`0\le a<B=3\cdot2^{D+1}`$, and take prefixes after all these anchors have appeared. Let $H$ be the length of the shortest prefix covering them. In this argument we only use $x$ appearing after the first $H$ entries, so $`x\ge B`$.

Let $E$ be the maximum over the chosen nodes and the individual anchors in $P$ of the number of such $`x\in N`$ yielding a required comparison with that anchor. Write $`e=H+E`$. For a node of depth $j$ take $`j+1\le m\le D`$. Let $R$ be a class modulo $`2^m`$ inside $N$ of largest count among these classes. For **every** class $T$ modulo $`2^{m+1}`$ inside $P$ we claim

```math
 M(T)\ \ge\ \frac23 M(R)-e. \tag{1}
```

Choose representatives $r,t$ for $R,T$ respectively. In the anchor set take the three residues satisfying

```math
 a\equiv 2r-t\pmod {2^{m+1}},\qquad
 a\equiv i\pmod3\quad(i=0,1,2),
```

using the least nonnegative solution in each case. These are in $P$, since $`2r-t\equiv t`$ modulo $`2^{j+1}`$. For $`x\in R`$ the third term $c$ is in $T$. The fourth term $d$ is congruent to $`2t-r`$ modulo $`2^m`$, a class inside $N$. Also $`d\equiv a\pmod3`$.

For each anchor, at most $`M(T)`$ choices of $x$ give a listed $c$, by injectivity. Across the three anchors **combined**, at most $`M(R)`$ give a listed $d$. This uses the disjoint residues modulo three, injectivity at a fixed anchor and the maximal choice of $R$. All remaining pairs after the first $H$ entries require a comparison in favor of $N$. Thus

```math
 3(M(R)-H)\le 3M(T)+M(R)+3E,
```

which proves (1).

## Iterating the count

Use $`m=j+1`$ in (1) and add the two inequalities for $T$. At every node $U$ at depth below $D$ we have

```math
 M(P)\ge \frac43 M(N)-2e,\qquad
 M(P)\ge\frac47 M(U)-\frac67 e. \tag{2}
```

Now start in $N$ at the original node and follow $s$ successive preferred children, with $`j+1+s\le D`$. The sum of the propagated errors in (2) is at most $2e$. Consequently the largest class $R$ inside $N$ modulo $`2^{j+1+s}`$ has

```math
 M(R)\ge (4/7)^s M(N)-2e .
```

Use (1) again at the **original** node, this time with $`m=j+1+s`$. There are $`2^{s+1}`$ choices of $T$ partitioning $P$. Hence

```math
 n\ge M(P)\ge 2^{s+1}\left(\frac23(4/7)^s M(N)-\frac73 e\right).
```

Rearranging gives the finite estimate

```math
 M(N)\le \frac34(7/8)^s n+\frac72(7/4)^s e . \tag{3}
```

The factor $`8/7`$ in the growth of the lower bound comes from using two children in (1) while the preferred share in (2) exceeds one half.

## Consequences and scope

Fix $k$ and $s$, set $`D=k+s`$, and follow preferred children from the root for $k$ steps. The complement of the resulting class is the union of the $k$ discarded siblings, each subject to (3).

For the concentration assertion choose preferences agreeing with the required comparisons. Then $`E=0`$. If $u$ unlisted vertices are ignored, $`E\le2u`$, because at a fixed anchor each ignored vertex can occur at most once as $c$ and once as $d$. When $`u=o(n)`$, divide (3) by $n$ and take the upper limit along the sequence. The limiting upper proportion outside the selected class is at most $`(3k/4)(7/8)^s`$. Taking $s$ arbitrarily large proves concentration. A single class contains at most $`Cn/2^k+1`$ integers in $`[0,Cn]`$. Now let $k$ grow.

For the second assertion take $k$ with $`C/2^k\lt\delta/4`$, then $s$ with $`(3k/4)(7/8)^s\lt\delta/4`$. At each node consider the two possible priorities. For each priority take the maximum, over single anchors, of the number of contrary requirements counted as in $E$. Choose the priority with smaller maximum. If at least $`\delta n`$ entries lie in $`[0,Cn]`$, summing (3) and allowing for the one retained class gives

```math
 \delta n\le Cn/2^k+1+(3k/4)(7/8)^s n
                +(7k/2)(7/4)^s(H+E).
```

Since $H$ is fixed, for all sufficiently large $n$ this forces $`E\ge\delta(4/7)^s n/(14k)`$. At a node attaining $E$, the other priority has at least as many contrary requirements for some single anchor. This gives both families before making their endpoints disjoint.

For either anchor the unordered pairs $`\{c,d\}`$ have maximum degree two. Greedily select $`\lfloor E/8\rfloor`$ disjoint pairs from the first family. Each selection meets at most four pairs of either family, leaving at least $`E/2`$ pairs available in the second. Another greedy selection gives the same number from that family, disjoint from the first. This proves the assertion, for instance with $`\eta=\delta(4/7)^s/(224k)`$.

If the prefixes include every sufficiently large length, the dominant residue for a fixed modulus eventually stops changing. Two consecutive prefixes differ by one point, so they cannot put more than three quarters of their entries into different classes once their lengths exceed four. The eventual choices are nested under reduction to a smaller power of two.

All arguments use only comparisons forced by an old pair. They allow different residue preferences at different prefixes and do not assume binary ordering of any part of the prefix. They also apply inside any fixed affine subray by restriction and rescaling. In particular, along a sequence of prefixes admitting the binary continuations in [the two-ray criterion](SPLIT-TAILS.md) at a fixed cut, the proportions on the two rays concentrate separately, even within each fixed residue class. If the two priorities are opposite at the root, the dominant parities on the two rays are opposite in the original integer coordinates.

A general listing could instead supply both orders of comparison in its unused tail. Even many disjoint pairs requiring different priorities need not form a cycle. The argument leaves open whether the signed listing exists.

## Sources and checks

Erdős and Graham discuss the singly infinite signed problem on [pp. 337–338 in 1979](https://fanchung.ucsd.edu/ron/papers/79_09_combinatorial_number_theory.pdf#page=13) and [pp. 21–22 in 1980](https://fanchung.ucsd.edu/ron/papers/80_11_number_theory.pdf#page=17). [Davis, Entringer, Graham and Simmons](https://fanchung.ucsd.edu/ron/papers/77_06_no_long_aps.pdf#page=9) force three via the positive subsequence. [Adenwalla, Theorem 1](https://arxiv.org/abs/2211.04451) avoids five. [Ho](https://arxiv.org/abs/2609.12780) and [Kohlmeyer and Kruer](https://hexagonmath.org/2611.00785v1) settle the positive-only four-term question. [Thompson](https://arxiv.org/abs/2609.13350) uses binary continuations for finite starts on the signed domain. [Lopez and collaborators](https://github.com/Alex-lop/erdos-195-197-paper) and [Roma-Shem](https://github.com/Roma-Shem/erdos-195-partial-results) give other constructions and fixed lag obstructions. The claim here concerns the distribution at prefixes and the number of contrary comparisons for arbitrary constant lag. It does not exclude that lag for a general order.

The [finite checker](check_concentration.py) enumerates supports to test the three-anchor count and its dependence on maximality. It checks 131,072 choices of which endpoints to include. In 5,628 cases the local count would fail if the largest class count in the bound for the fourth terms were replaced by the size of a preselected input class. The proof above supplies the limiting argument. Written self-check only, with no independent review or Lean verification.
