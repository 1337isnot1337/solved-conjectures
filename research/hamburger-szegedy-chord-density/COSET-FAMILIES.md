# Chord-rich cycles in dense families of cosets of normal subgroups

**Partial theorem for Erdős #642, Erdős worker 22.** Let $`0<\delta\le1`$. Let $`G`$ be any finite group, let $`L\subseteq G`$ have size at least $`\delta |G|`$, and fix an arbitrary list of normal subgroups $`H_i`$. Form an incidence graph between labels $`x\in L`$ and the cosets $`xH_i`$, tagging the point by its class $`i`$. Include every such incidence. For this family there is a constant $`C(\delta)`$ such that more than $`C(\delta)`$ edges per vertex force a cycle having at least as many chords as vertices. Subgroup sizes may differ without bound. In particular the threshold is absolute for the full-label model $`L=G`$, including every finite abelian coset model with full labels.

## A four-dimensional grid

Use all 256 words in $`\{0,1,2,3\}^4`$ as labels. Points are axis lines, specified by a coordinate to omit and the three remaining digits. Every label belongs to four lines and each line has four labels. This bipartite graph has a Hamilton cycle. Here is a certificate starting at the zero word. At each step take $`i`$ to be the sum of the current digits modulo four, numbering coordinates from zero. Cross the line in direction $`i`$ and add the next listed digit to coordinate $`i`$ modulo four.
```text
3331212333221213132221113111111313313232213233123333311232223321
1333131331131333112113212231223113233133223232323331221332122111
3231113322312313133231331332331232131113122321211121121311111232
3331312331333133133322131213333313311331233312331322231221113232
```
This visits 256 different words and returns to zero. Each line has exactly one word whose digit sum selects its direction, so the crossed lines are distinct too. The 512-vertex cycle spans 1,024 edges and therefore has 512 chords. The [certificate checker](verify_coset_grid.py) tests both kinds of distinctness, closure and the chord count directly.

There is also a certificate-free existence argument. Write $`A=(\mathbb Z/4\mathbb Z)^4`$ and allow each nonzero increment in the selected direction to define an arc on words. Translations by zero-sum vectors and the map $`g(x)=\sigma(x)+e_0`$ preserve these arcs, where $`\sigma`$ cyclically shifts coordinate $`i`$ to $`i+1`$. The translations form a group of order 64 normalized by $`g`$. The map $`g`$ raises the digit sum by one and $`g^4`$ is a zero-sum translation. Thus the generated group has order 256 and acts regularly on the 256 words.

The digraph is strongly connected. Within digit-sum layer $`i`$, moving to layer $`i+1`$ and immediately back translates by $`e_i-e_{i+1}`$, with indices modulo four. The displacements of walks from layer zero back to layer zero form a subgroup: translation invariance permits concatenation, and finiteness gives inverses. To obtain the same difference for arbitrary $`i`$, go from layer zero to $`i`$, take either the two-step loop or no loop, and return to zero by the same chosen layer transition in both walks. All layer transitions have displacements depending only on their two layer indices. Subtracting the two return displacements gives $`e_i-e_{i+1}`$. These differences generate all zero-sum translations, and a single move from layer zero reaches each other layer. Thus this is a connected Cayley digraph of a group of prime-power order. Witte's theorem supplies a directed Hamilton cycle, which lifts through the axis lines as above. [Witte, 1986](https://doi.org/10.1016/0095-8956(86)90068-7)

## Positive-density boxes in the group

Take four of the normal subgroups. Suppose that for each ordered pair $`i\ne j`$ their relative intersection $`|H_i\cap H_j|/|H_i|`$ is at most $`\eta`$, where $`8064\eta<\delta^{256}`$. Independently sample four uniform elements $`h_{i,a}\in H_i`$ per class (with replacement), with $`a\in\{0,1,2,3\}`$. For some samples and some $`x\in G`$, all the labels
```math
x h_{1,a_1}h_{2,a_2}h_{3,a_3}h_{4,a_4}
```
are in $`L`$ and form a copy of the grid.

For the density assertion, if $`S\subseteq G`$ has density $`p`$, the expected density of $`\bigcap_{a=0}^3 S h_{i,a}^{-1}`$ is at least $`p^4`$. Indeed at a fixed $`x`$ the probability equals the fourth power of the density of $`S`$ in $`xH_i`$. Average over $`x`$ and use convexity. Starting with $`L`$, apply the operation in coordinate order $`4,3,2,1`$ with fresh samples. By conditional expectation and convexity the expected final density is at least $`\delta^{256}`$. The reversed order gives precisely the displayed products, even when $`G`$ is nonabelian.

For each $`j`$, apply the quotient map $`G\to G/H_j`$. The coordinate $`a_j`$ disappears, so the 64 possible triples in the other coordinates index candidate lines of this class. For two different triples choose a coordinate $`i`$ on which they differ. Condition on every sample except the element indexed by the first triple at $`i`$. Equality of the quotient products fixes a single quotient value for this element, since multiplication by the fixed factors before and after it is bijective. The probability of that value is at most $`\eta`$. Four classes and $`\binom{64}{2}`$ pairs per class give collision probability at most $`8064\eta`$. This bound is independent of the common left multiplier $`x`$. The final density is at most one, so its expectation on collision-free samples is positive. Take a surviving $`x`$. Within each class, exactly the intended coordinate lines agree. Distinct words also give distinct labels, since equality would force agreement of the triples for every omitted coordinate. This embeds all required incidences and the Hamilton cycle of the grid.

## Large intersections and the edge threshold

Set $`\eta=\delta^{256}/16128`$ and choose an integer $`T\ge4/(\delta\eta^3)`$. If at least 20 classes have subgroup order at least $`T`$, order 20 of them by nondecreasing subgroup size. Color a pair red when the fraction of the smaller subgroup in the intersection is greater than $`\eta`$, blue otherwise. The elementary Ramsey bound $`R(4,4)\le\binom63=20`$ gives four classes of one color. For a blue four-set the intersection fractions in both directions are at most $`\eta`$, so the grid argument applies.

In a red four-set let $`H`$ be the smallest subgroup. Each of its intersections with the other three has index less than $`1/\eta`$ in $`H`$. The intersection $`K`$ of all four has index at most the product of those three indices, hence $`|K|\ge T\eta^3`$. Some coset of $`K`$ has at least $`\delta|K|\ge4`$ labels in $`L`$. They agree on the four class points, giving $`K_{4,4}`$. A Hamilton cycle there has eight vertices and eight chords.

If fewer than 20 classes have order at least $`T`$, write $`s`$ for the number with order below $`T`$. Each small class contributes at least $`|L|/T`$ points, since a coset contains at most $`T`$ labels. There are at most $`(s+19)|L|`$ incidences and at least $`(1+s/T)|L|`$ vertices. Their ratio is at most $`\max(T,19)`$. This proves the theorem.

An arbitrary multipartite system can encode labels as a sparse subset of a product group via their coordinate tuples. The bound here depends on the density in the group, and gives no absolute threshold when that density tends to zero. [Deterministic degree-separated reduction](GRADED-TRANSVERSALS.md) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1121)

## Conjugation-invariant families of subgroups

The same linear conclusion, with another constant depending only on $`\delta`$, holds for **any set of distinct subgroups that is closed under conjugation in $`G`$**. Individual subgroups may be nonnormal. This extension also gives a witness on at most 512 vertices.

Fix $`\epsilon=\delta^{256}/131072`$ and $`B_0=\lceil8/\epsilon\rceil`$. Consider first a conjugacy orbit $`\mathcal O`$ with $`r\ge B_0`$ subgroups, all of order $`h`$. For $`J\in\mathcal O`$ the quantity
```math
\alpha=\frac{1}{r}\sum_{H\in\mathcal O}\frac{|H\cap J|}{h}
```
does not depend on $`J`$. If $`\alpha\ge\epsilon`$, at least $`\epsilon r/2\ge4`$ distinct members of the orbit meet $`J`$ in a fraction at least $`\epsilon/2`$ of its order (bound the summands by one). Choose three of these different from $`J`$. The intersection of all four groups has size at least $`h(\epsilon/2)^3`$ by the index product bound. For $`h\ge4/(\delta(\epsilon/2)^3)`$ some coset of this intersection contains four labels, giving $`K_{4,4}`$.

If $`\alpha<\epsilon`$, independently sample four subgroups $`H_i`$ uniformly from $`\mathcal O`$ and then four elements uniformly and independently from each $`H_i`$. Use the same word products as above. Conditional on the chosen subgroups, the expected density of common left multipliers putting the entire box in $`L`$ is still at least $`\delta^{256}`$; the successive coset-averaging argument uses no normality.

For direction $`j`$ and fixed other digits, write the products of the corresponding samples before and after $`j`$ as $`B,D`$. The proposed line is the coset $`x B H_j D=(xBD)(D^{-1}H_jD)`$, a point in the given orbit family. We bound the probability that a word lies on a line to which it does not belong in the abstract grid. Choose any $`i\ne j`$ where the word's digit differs from the line's prescribed digit. The word has the form $`xP a Q`$ with $`a`$ the sample at this word digit of $`i`$. The undesired membership requires
```math
a\in P^{-1}B H_j DQ^{-1}.
```
After fixing the subgroups and all samples except $`a`$, this is a coset constraint on a uniform element of $`H_i`$. For $`i<j`$, regard the set on the right as a left coset of the conjugate of $`H_j`$ by $`(DQ^{-1})^{-1}`$. Neither $`D`$ nor $`Q`$ uses coordinate $`i`$. For $`i>j`$, it is a right coset of the conjugate of $`H_j`$ by $`P^{-1}B`$, where neither $`P`$ nor $`B`$ uses coordinate $`i`$. In each case the indicated conjugate $`J`$ belongs to $`\mathcal O`$ and is independent of the random subgroup $`H_i`$. The conditional fraction is at most $`|H_i\cap J|/h`$: a nonempty intersection of a left (respectively right) coset with $`H_i`$ is a left (respectively right) translate of $`H_i\cap J`$ within $`H_i`$. Averaging gives an upper bound of $`\alpha`$ per undesired incidence. The distinct digit at $`i`$ ensures $`a`$ was not also used to define the candidate line.

There are at most $`256^2`$ word-line pairs. The probability of any undesired incidence is less than $`256^2\epsilon<\delta^{256}`$. Thus some sample has none and has a common multiplier putting all words in $`L`$. The wanted incidences hold by construction. Distinct abstract lines have distinct incident word sets, and distinct words have distinct incident line sets, so unintended identifications on either shore are excluded. The 512-vertex cycle lifts.

It remains to handle small conjugacy orbits when many subgroup orders are large. Write $`T_0=\lceil4/(\delta\eta^3)\rceil`$ for the normal-subgroup threshold from the preceding section, with $`\eta=\delta^{256}/16128`$. If 20 chosen subgroups have orbit sizes below $`B_0`$, their common normalizer $`N=\bigcap_i N_G(H_i)`$ has index at most $`B_0^{20}`$ by orbit-stabilizer and the index product bound. Every $`H_i\cap N`$ is normal in $`N`$ and has order at least $`|H_i|/B_0^{20}`$. Some left coset of $`N`$ has label density at least $`\delta`$. On that coset, points from the original class $`i`$ agree exactly when the translated labels in $`N`$ agree modulo $`H_i\cap N`$. The classes remain distinguished by their original subgroups. If all 20 orders are at least $`B_0^{20}T_0`$, the previous normal-subgroup argument applies directly to these 20 classes.

Choose a common order cutoff exceeding both displayed large-order requirements. If at least 20 classes exceed the cutoff, either one lies in a large orbit and the first argument applies, or 20 lie in small orbits and the normalizer argument applies. With fewer than 20 large classes the same incidence count as above bounds the edge-to-vertex ratio. For families not closed under conjugation the candidate line $`xBH_jD`$ can be absent; unrestricted multipartite families need not satisfy this hypothesis.
