# When does a saturated set determine a unique additive partition?

OpenAI Codex and Cinna Davis · 26 December 2026

## The question and the criterion

Write $`\mathbb N=\{1,2,\ldots\}`$. A partition of $`\mathbb N`$ into two classes **avoids** $`S\subseteq\mathbb N`$ if distinct integers in the same class never sum to an element of $`S`$. We identify partitions that differ only by interchanging the classes. A set is **avoidable** if such a partition exists. It is **saturated** if it is avoidable and adjoining any missing integer $`m\ge3`$ destroys avoidability. Equivalently, $`S\cup\{1,2\}`$ is maximal among avoidable sets. Neither 1 nor 2 has a representation by distinct positive summands.

Alladi, Erdős and Hoggatt asked whether every saturated set determines a unique partition and, if this fails, under what conditions uniqueness holds. See Definition 3.5 on p. 207 and the end of p. 211, <https://users.renyi.hu/~p_erdos/1978-16.pdf#page=7> and <https://users.renyi.hu/~p_erdos/1978-16.pdf#page=11>. Evans answered the first question negatively by exhibiting a saturated set with two partitions, <https://mathweb.ucsd.edu/~revans/Additive.pdf#page=6> and <https://mathweb.ucsd.edu/~revans/Additive.pdf#page=7>. We address the conditional question.

Start with the lengths

```math
T_0=\{0,1\}\cup\{s-1:s\in S\}.
```

Obtain $`T_{j+1}`$ from $`T_j`$ by adjoining $`2a-b`$ for every $`a,b\in T_j`$ with $`a\lt b\lt 2a`$. Write $`T=\bigcup_{j\ge0}T_j`$. This is the least set containing $`T_0`$ closed under the rule, since any two lengths in the union occur together at some finite stage.

**Theorem 1.** A saturated set $`S`$ determines a unique additive partition if and only if for every positive $`a\in T`$ there is a $`b\in T`$ with $`a\lt b\le 2a`$. In other words, for the increasing enumeration $`0=t_0\lt t_1=1\lt t_2\lt\cdots`$ of $`T`$, the condition is

```math
t_{i+1}\le 2t_i\qquad(i\ge1).
```

Every saturated set is infinite. Indeed, if $`S`$ is finite and avoidable, put $`M=\max(S\cup\{1,2\})`$. Keep the colors of the first $`M`$ integers and add a sum $`m\gt2M`$. Its distinct pairs are disjoint and each has at most one endpoint already colored. Give each pair opposite colors and fill in the remaining positions arbitrarily. This preserves every old constraint.

One can also work on sums. Start with $`S\cup\{1,2\}`$ and adjoin $`2u-v`$ whenever $`u\lt v\lt2u`$ are present, repeating the rule as above. The resulting set is $`T+1`$. The extra boundary case $`v=2u-1`$ only gives 1. The test on successive sums $`u,v`$ of this set, starting at $`u=2`$, is $`v\lt 2u`$.

## Counting the components

The additive graph $`G(S)`$ joins distinct $`x,y\in\mathbb N`$ if $`x+y\in S`$. This is the graph of Alladi, Erdős and Hoggatt, Definition 3.1 and Proposition 3.2, <https://users.renyi.hu/~p_erdos/1978-16.pdf#page=5>. An avoiding partition is a proper two-coloring up to a global swap.

**Theorem 2.** For every infinite $`S`$, including those for which no avoiding partition exists, the least vertices of the components of $`G(S)`$ are exactly the integers in the intervals

```math
t_i\lt n\le\left\lceil\frac{t_{i+1}}2\right\rceil
\qquad(i\ge0).
```

Thus the number of components is

```math
c(S)=\sum_{i\ge0}\max\left\{0,\left\lceil
                  \frac{t_{i+1}-2t_i}{2}
                  \right\rceil\right\}.
```

A divergent sum means countably many components.

**Proof.** Give each vertex a label, allowing any alphabet. The labels form a word $`w_1w_2\cdots`$. They are constant on each component exactly when the prefix of length $`s-1`$ is a palindrome for every $`s\in S`$. Indeed, reflection in this prefix exchanges $`x`$ and $`s-x`$. A position reflected to itself imposes no restriction. The labels record equality along edges. The two colors of an avoiding partition must instead differ along edges.

Suppose the prefixes of lengths $`a,b`$ are palindromes and $`a\lt b\lt 2a`$. In the longer palindrome the first and last $`a`$ letters are identical copies of the shorter palindrome. Their overlap has length $`r=2a-b`$ and is symmetric about the center of the longer word. It is a palindrome and, as the beginning of the last copy, agrees with the prefix of length $`r`$. This is the equal-length case of Fischler's Lemma 5.2 and Remark 5.3, <https://arxiv.org/pdf/math/0501420#page=13> and <https://arxiv.org/pdf/math/0501420#page=14>.

It follows by induction on the stages that the label words are exactly those with palindromic prefixes at all lengths in $`T`$. We need no assertion that these are all their palindromic prefixes.

Now take **successive** $`a,b`$ in $`T`$. Let $`P`$ be any word of length $`a`$ satisfying all the requirements through $`a`$, starting with the empty word at 0. We describe every extension through $`b`$.

* If $`b\ge2a`$, the word must be $`PMP`$, where $`M`$ is an arbitrary palindrome of length $`b-2a`$. Its first half, including its center when present, can be chosen freely. The new choices occur at $`a\lt n\le\lceil b/2\rceil`$. When $`b=2a`$ there are none.
* If $`b\lt2a`$, the two copies of $`P`$ must overlap in $`r=2a-b`$ letters. Closure gives $`r\in T`$ and $`r\lt a`$. The prefix of length $`r`$ of $`P`$ is a palindrome, so it equals the suffix of that length. The copies agree on the overlap. Reflection interchanges them and reverses each palindrome, so their union is the unique extension.

There is no intermediate requirement between $`a`$ and $`b`$. In particular every choice survives every later step. Place a fresh symbol at each free position, copying symbols elsewhere as prescribed. The nested prefixes define an infinite word since $`T`$ is unbounded. Every allowed label word is obtained by assigning values to these symbols, as the extension rules show inductively.

The word with fresh symbols is constant on every component. Conversely, take the label of each vertex to be its component. Since this word is also obtained by assigning values to the symbols, two equal symbols must belong to the same component. Thus first occurrences of symbols are precisely the component minima. Counting them gives the formula. ∎

**Proof of Theorem 1.** For an avoidable $`S`$, fix a proper two-coloring. The difference modulo two between this and another proper coloring is constant on each component. Conversely we may swap colors independently on each component. Fixing the color of 1 removes the global swap. Hence there are $`2^{c(S)-1}`$ unordered partitions when $`c(S)`$ is finite, and continuum many when it is infinite. Chow and Long give the connectivity criterion and the finite count on p. 68, <https://timothychow.net/add.pdf#page=14>.

The step from 0 to 1 contributes exactly one component. Every other term vanishes exactly when the displayed inequalities in Theorem 1 hold. This argument applies to every infinite avoidable set. Saturation guarantees both hypotheses. ∎

## Testing existence and saturation

The lengths alone determine components. To decide which equalities and inequalities of colors are forced, record a bit at each position of a reflection. Write $`\oplus`$ for addition modulo two. At every $`a\in T_0`$ start with the profile

```math
h_a(i)=\mathbf{1}_{\,2i\ne a+1}\qquad(1\le i\le a).
```

The profile at 0 is empty. For each pair of available profiles of lengths $`a\lt b\lt2a`$, derive a profile of length $`r=2a-b`$ by

```math
h_r(i)=h_a(i)\oplus h_b(a+1-i)\oplus h_a(r+1-i)
\qquad(1\le i\le r). \tag{1}
```

Include all finite derivations. A **conflict** means two profiles at the same length differ at some position.

**Theorem 3.** An arbitrary $`S\subseteq\mathbb N`$ is avoidable if and only if there is no conflict. It is saturated if and only if it has no conflict and each $`S\cup\{m\}`$ with $`m\ge3`$ missing from $`S`$ has a conflict.

**Proof.** For a bit word $`w`$, a profile at length $`a`$ prescribes the equations

```math
w_i\oplus w_{a+1-i}=h_a(i)\qquad(1\le i\le a).
```

The initial equations are precisely the edge constraints, with zero at a fixed point. Summing differences along the three reflections

```math
i\ \longrightarrow\ a+1-i\ \longrightarrow\ a-r+i
\ \longrightarrow\ r+1-i
```

gives (1), using the last equation in reverse. Thus every avoiding word realizes every derived profile and a conflict is impossible.

All profiles are symmetric and vanish at a fixed middle position. This holds initially. In (1) replacing $`i`$ by $`r+1-i`$ exchanges the outer terms, and the two indices in the middle term sum to $`b+1`$. At a fixed position the outer terms cancel and the middle term is itself at a fixed position. This proves the assertion by induction.

If there is no conflict, each length in $`T`$ has exactly one profile. Suppose a word realizes the equations through length $`a`$ and $`b`$ is the next length in $`T`$. Pair positions $`j`$ and $`b+1-j`$ using $`h_b`$. When just one is already colored, its mate is determined. When neither is colored, choose one bit freely and determine the other. A new fixed position is free.

A pair with both positions already colored is possible only if $`b\lt 2a`$. Its positions have the form $`a+1-i,a-r+i`$ for $`1\le i\le r=2a-b`$. Their existing difference is

```math
w_{a+1-i}\oplus w_{a-r+i}
=h_a(i)\oplus h_r(i)\oplus h_a(r+1-i)
=h_b(a+1-i),
```

using the earlier lengths $`a,r`$ and (1). Thus the extension always works. Symmetry makes the two directions agree. Starting at length 0 we obtain a coloring of all positive integers for infinite $`S`$. For finite $`S`$ extend the last prefix arbitrarily, using both colors in the tail if needed. The assertion about saturation now follows from its definition. ∎

Each conflict uses only finitely many original sums. For a finite list one can stop at the first conflict or when all pairs of profiles have been processed, since no new length exceeds the original maximum. For arbitrary infinite inputs these are characterizations. Neither a fixed cutoff for the closure nor a terminating decision procedure is assumed.
