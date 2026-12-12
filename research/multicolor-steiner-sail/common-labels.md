# A common abelian labeling forces a density gap

[The one-sail question](README.md) · [Matching criterion](matchings.md) · [A construction using different labelings](large-modulus.md) · [Finite checks](check_common_labels.py)

**Theorem.** Fix a number of colors $t$ and a constant $`C>0`$. There exists $`\epsilon=\epsilon(t,C)>0`$ with the following property for all sufficiently large $N$. Label $N$ vertices by distinct elements of **one** abelian group, which can be infinite. Color some pairs with $t$ colors. Suppose they can be partitioned into at most $CN$ monochromatic matchings satisfying both conditions below.

- For each matching, either all its pairs have the same sum or all have the same difference up to sign. The choice can depend on the matching.
- Within the endpoints of a matching, no edge of that matching lies in a triangle of its own color.

Then at least $`\epsilon N^2`$ unordered pairs are missing.

The second condition is [admissibility](matchings.md). There is no restriction on how the colors depend on the endpoints. There is also no uniform bound assumed on the number of times a sum or difference can be used.

For example, a construction by a single XOR table cannot even cover a proportion tending to one. For Steiner triple systems, suppose we have a common abelian labeling so that for every point and every color the pairs completing the point to a block of that color can be split into a bounded number of matchings of the stated arithmetic kinds. Then every sufficiently large such system has a monochromatic sail. Indeed a sail-free coloring would give the forbidden partition by [the forward matching argument](matchings.md#from-a-system-to-matchings). This includes the case in which the bound holds only on average over points and colors. We do not know how to impose a common labeling on arbitrary matchings.

## 1. Extracting a set with few differences

Suppose the theorem fails. Along a sequence with $`N\to\infty`$ let only $`o(N^2)`$ pairs be missing. Give each matching a fixed type, sum or difference, breaking ties arbitrarily. Refine each color by this type. Admissibility still holds.

There is a subset $A$ with

```math
 n=|A|\gg_C N,\qquad |A-A|\le L n
```

for a fixed $L$. Here is the short dense-graph argument. Take two copies of the vertices and join $x$ on the left to $y$ on the right when their pair has the more frequent type. The edge density is at least $1/3$ for large $N$. All these edges have values $`x+\sigma y`$ in a set of size at most $2CN$, where the single sign $`\sigma`$ corresponds to this type.

Call a left ordered pair poor if it has fewer than $`10^{-6}N`$ common neighbors. For the neighborhood $U$ of a uniformly chosen right vertex, the expected number of poor ordered pairs in $U$ is at most $`10^{-6}N^2`$. The probability of $`|U|\ge N/6`$ is at least $1/5$, by its mean. Thus some such $U$ has at most $`10^{-4}N^2`$ poor ordered pairs. Remove vertices with more than $`|U|/4`$ poor partners in $U$. Fewer than half are removed. Call the rest $A$.

For any $`x,y\in A`$ at least $`|U|/2`$ points of $U$ are good partners of both. Each can be the middle of at least $`(10^{-6}N)^2`$ walks of length four from $x$ to $y$. The alternating sum of the four edge values, always written with the left vertex first, is $x-y$. The starting point and the ordered four values recover the walk. Taking one starting and ending pair for each difference gives $`\Omega(N^3)`$ disjoint value tuples per difference, out of $`O_C(N^4)`$ tuples. This proves the assertion.

Restrict to $A$. We still have $`o(n^2)`$ missing pairs. For $`\sigma\in\{1,-1\}`$, let $`k_\sigma(s)`$ be the number of matchings of the specified type using value $s$, counting a difference for both signs. Thus, for a constant $B$ independent of the order,

```math
 \sum_s \big(k_1(s)+k_{-1}(s)\big)\le B n .
 \tag{1}
```

Write $D=A-A$. We will use $`|rD|\le L^{2r}n`$ for each positive integer $r$, the Plünnecke–Ruzsa bound. To recall the argument, take a nonempty $`X\subseteq A`$ minimizing $`\rho=|X-A|/|X|\le L`$. For any finite $Y$ one has $`|X+Y-A|\le \rho|X+Y|`$. Indeed add the translates $X+y$ one at a time. If the overlap with the earlier union is $Z+y$, the new contribution after subtracting $A$ is at most $`|X-A|-|Z-A|\le\rho(|X|-|Z|)`$, by minimality, including the empty overlap. Iteration gives $`|X-rA|\le L^r|X|`$. For each $`d=u-v\in rA-rA`$ fix one representation. The pairs $`(x-u,x-v)`$ with $`x\in X`$ recover $d$ and $x$. Counting them gives the bound.

## 2. A recurrence estimate with constants independent of the order

Fix a positive integer $l$, a finite nonempty set $`V\subseteq\mathbb Z^l`$ containing zero and $`\delta>0`$. Suppose

```math
 E\subseteq A\times D^{l-1},\qquad |E|\ge\delta n^l .
```

There are at least $`\gamma n^{l+1}`$ pairs $`(u,h)`$, with a constant $`\gamma>0`$ depending only on $`L,l,V,\delta`$, for which

```math
 u+vh\in E\quad\text{for every }v\in V,\qquad h\in D .
 \tag{2}
```

Here $vh$ means the tuple of integer multiples of $h$. Translate $A$ in the ambient coordinate box so it is contained in $D$.

For each fixed $m$ there are $`\gg_{m,L} n^m`$ tuples $`(h_1,\ldots,h_m)\in D^m`$ whose subset sums all belong to $D$. Indeed count cubes in $A$, allowing degeneracies, with a base point and $m$ increments. Let $R$ be the number of possible bases for a given tuple. Summing $R^2$ over the tuples counts cubes with one more increment, since the difference of the two bases gives that increment. Starting at $n$ and applying Cauchy–Schwarz on at most $`(Ln)^m`$ tuples at stage $m$ gives $`\gg_{m,L}n^{m+1}`$ cubes. Every subset sum is the difference of two vertices, and each tuple has at most $n$ bases.

For any of these tuples and any word $`w\in V^m`$ the shifts $`\sum_i w_i h_i`$ lie in $`(rD)^l`$, with $r$ depending **only on $V$**. Group the indices by their letter and use the subset-sum property. Hence for a base $z$ uniform in $`((r+1)D)^l`$ the expected density of words satisfying

```math
 z+\sum_i w_i h_i\in E
```

is bounded below by a positive constant independent of $m$. This follows by counting $|E|$ successful bases for each word and applying the bound on sumsets. A positive proportion of bases attain at least half this lower bound.

Now choose $m$ sufficiently large by the [density Hales–Jewett theorem, Theorem 1.4](https://arxiv.org/pdf/0910.3926#page=2). Each such base admits a line of successful words with nonempty variable set $I$. Fixing the constant positions gives $u$, and $`h=\sum_{i\in I}h_i`$ lies in $D$. These give (2). We have counted $`\gg n^{m+l}`$ choices of base and tuple. For a fixed output and fixed line there are at most $`|D|^{m-1}`$ preimages, since all increments except one in $I$ determine the last, and the base is then determined. There are only a bounded number of lines. This proves (2).

## 3. Bounding the cost by the first differing coordinate

We construct positive integers $`K_1,K_2,\ldots`$ independent of $n$. For each fixed $j$, in all sufficiently large examples there are $`\ge\delta_j n^{j+1}`$ tuples $`(z,g_1,\ldots,g_j)\in A\times D^j`$, where $`\delta_j>0`$, with all of the following properties. The points

```math
 x_a=z+\sum_{i=1}^j a_i g_i,\qquad a\in\{0,1\}^j
```

are distinct, belong to $A$ and span a complete graph. For any distinct strings $a,b$, if $i$ is their **first** differing position, then

```math
 k_\sigma(x_a+\sigma x_b)\le K_i \qquad(\sigma=1,-1).
 \tag{3}
```

Start with all bases at $j=0$. For the step let $E$ be the set of tuples just constructed. Apply (2) with $`l=j+1`$ and take $V$ to consist of zero, the unit vector in the base coordinate and the multiples by $`-1,1,2`$ of each unit vector in an increment coordinate. Adjoin the new increment $h$.

Both layers of the larger cube lie in $A$ by the two base choices. For strings already differing in the first $j$ positions, let $i$ be their first difference. The coefficient of $g_i$ in either tested value is $1$ or $-1$. The new bit pair changes that value by $ch$ with $`c\in\{-1,0,1,2\}`$. For the sum the old coefficient is $1$, and for the difference $`|c|\le1`$. Consequently that new value equals the old value in a tuple guaranteed by (2), replacing $g_i$ by $`g_i`$, $`g_i-h`$, $`g_i+h`$ or $`g_i+2h`$. This preserves (3).

For identical prefixes the new tested values are $`2x_a+h`$ and $`\pm h`$. For each fixed old tuple and prefix, by (1) at most $`O(Bn/K_{j+1})`$ choices of $h$ have an excessive cost. There are at most $`n(Ln)^j`$ old tuples and $`2^j`$ prefixes. Choose $`K_{j+1}`$ large enough to lose less than one third of the bound in (2).

Finally remove cross-layer coincidences and missing edges. For each pair of prefixes, fixing the $j$ old increments and the two cross-layer vertices determines $z$ and $h$. At most $`(Ln)^j(o(n^2)+n)`$ tuples fail for that pair. This leaves a fixed positive fraction for large $n$, proving the induction.

## 4. A monochromatic family with a common value

We recall the needed [infinite parameter-word theorem, Hubička, Theorem 3](https://arxiv.org/pdf/2009.00967v5#page=6), a consequence of the Carlson–Simpson theorem. A two-parameter word over the binary alphabet also uses two named variables, each occurring at least once, with their first occurrences in order. In any finite coloring of all finite two-parameter words there is an infinite word $W$ using infinitely many ordered variables such that all substitutions of finite two-parameter words into $W$ have the same color. For a substitution of length $m$, stop just before the first occurrence of variable $m+1$ and replace each of the first $m$ variables by its letter of the substitution. Earlier variables may occur again arbitrarily late.

For each $j$ record the refined edge coloring of one cube from Section 3 on the binary strings of length $j$. Use it to color a two-parameter word of length $j$ by evaluating the two variables at $(0,1)$ and $(1,0)$ and taking the color of the resulting unordered pair. Apply the theorem. For any $m$, among strings of length $m$ take any antichain in the coordinatewise order. Substituting them into $W$ gives a monochromatic clique on the level just described. Indeed two incomparable strings have both kinds of unequal coordinate. Keep equal coordinates as constants and replace the two kinds of unequal coordinate by the two variables in order of first appearance. Evaluation recovers the unordered pair before and after substitution.

Let $s$ be the position in $W$ of its first variable, indexing from one. The common refined color specifies one arithmetic type for these cliques. Put $`R=K_s+1`$ and $`m=2+2R`$. Take $R$ different balanced binary tails $u$ of length $2R$ with $R$ ones. Form pairs of input strings as follows.

- For sum type take $`01u`$ and $`10\bar u`$, with $`\bar u`$ the bitwise complement.
- For difference type take $`01u`$ and $`10u`$, in the displayed order.

In either case all $2R$ strings are distinct and have the same weight, hence form an antichain. Each designated pair first differs at position $s$ after substitution. For sum type the coordinatewise sums are identical across all designated pairs, including any constants in $W$. For difference type the ordered coordinatewise differences are identical. These facts survive all repetitions of variables. In the actual cube the pairs therefore have one common value of the indicated type, with at most $`K_s`$ matchings by (3). Two of the pairs lie in the same matching. Within the monochromatic clique an endpoint of one sees both endpoints of the other, contradicting admissibility.

This proves the theorem. The first-coordinate bound is essential to this argument. The dimension of the output cube may depend on $`K_s`$, and its later coordinates need not have any comparable bound.

## Scope and checks

The [one-sail question](https://real.mtak.hu/162638/1/98.pdf#page=2) for arbitrary systems stays open. The growing-modulus construction changes the vertex map with the translation chosen for an edge. The theorem here requires a single labeling shared by all matchings.

The [finite script](check_common_labels.py) checks the first-coordinate substitutions, including both signs and the coefficient two, and the common-value antichains for parameter words with repetitions. The compactness in Section 4 is supplied by the cited infinitary theorem. No bounds on the size threshold are asserted.

Written research for [issue 852](https://github.com/1337isnot1337/solved-conjectures/issues/852) by Cinna Davis with OpenAI Codex, astra25 codex8-2, 12 December 2026. Author checks only. No independent review, refereeing or Lean verification claimed.
