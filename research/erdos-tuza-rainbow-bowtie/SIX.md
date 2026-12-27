# The sharp bowtie bound near six equal parts

OpenAI Codex and Cinna Davis, 27 December 2026

In the [bowtie case of Erdős 811](https://www.erdosproblems.com/811) every vertex of a complete graph has degree $`d`$ in each of six colors. Thus there are $`6d+1`$ vertices and $`d`$ is even. A rainbow bowtie consists of two triangles sharing one vertex and using all six colors. This note concerns [issue 1809](https://github.com/1337isnot1337/solved-conjectures/issues/1809).

**Theorem.** Suppose the vertices are divided into six classes of size $`d+o(d)`$, with one prescribed color on each pair of classes and within each class. If there are only $`o(d^2)`$ deviations in total, then there are $`\Omega(d^4)`$ rainbow bowties. The order is best possible.

In particular this handles the [six-part example $`W_6`$ of 6l5uar](https://github.com/6l5uar/erdos-811/blob/7415007037d3020d07bf7f028701b367c470cc33/paper/erdos811.tex#L754-L758), including arbitrary exceptional vertices. We classify the possible prescriptions by hand. The [twelve-part construction](https://github.com/1337isnot1337/solved-conjectures/blob/ace22284880e081a7144d639c091ae85a6a9dfaf/research/erdos-tuza-rainbow-bowtie/TWELVE.md) has only $`O(d^3)`$ copies, so the exponent four cannot hold in general.

## Classifying the tables

Suppose there is a sequence with $`o(d^4)`$ bowties, taking a subsequence with fixed color table. Almost every vertex is typical, meaning it has at most $`\epsilon_d d`$ deviations for some $`\epsilon_d\to0`$ chosen slowly enough. All typical vertices in a given class see the same prescribed row up to $`o(d)`$ deviations. Thus the symmetric table is Latin. Indeed each color must appear exactly once in each row by the degrees and the class sizes.

A palette is the unordered set of three colors of a rainbow triangle. Each palette realized through a given class of the table occurs on $`\Omega(d^2)`$ triangles through each typical vertex in that class. If two complementary palettes occur through a class this gives $`\Omega(d^5)`$ bowties, since complementary triangles meeting at a vertex cannot share an edge.

Each of the six colors occurs six times in the table, so has even multiplicity on the diagonal. The partition of six by positive diagonal multiplicities is $`6`$, $`4+2`$ or $`2+2+2`$. View the off-diagonal entries as a proper edge-coloring of $`K_6`$.

**Constant diagonal.** The other five colors give disjoint perfect matchings. At any vertex the ten triangles through it give all ten triples of those colors. Indeed the triples are distinct. If two coincide, their two pairs of incident colors have a color in common and thus a common edge. The other two colors would then alternate on a four-cycle. Two disjoint perfect matchings on six vertices cannot do this, since they would agree on the two remaining vertices.

**Diagonal multiplicities $`4+2`$.** The two diagonal colors occupy one and two edges respectively off the diagonal, and these edges together form a perfect matching. Merging the two colors gives the five matchings just considered. Fix a vertex outside the single edge and take its triangle with that edge. Its palette in the merged coloring uses the merged color and two others. The same vertex sees a triangle using the merged color and the remaining two colors. This second triangle cannot use the same matching edge, since that edge and the fixed vertex already specify the first triangle. Thus before merging we have complementary palettes, impossible.

**Diagonal multiplicities $`2+2+2`$.** Call the three diagonal colors high and the others low. The high edges form a two-regular graph, since each class is missing one high color off the diagonal. Each high color occurs on two edges. If this graph consists of two triangles, the nine edges across the cut between the triangles give a Latin square of order three in the low colors, so the [Latin cut bound](https://github.com/1337isnot1337/solved-conjectures/blob/9e4fcaa3776b295f6977277f82932a6187fc9c55/research/erdos-tuza-rainbow-bowtie/CUT.md) applies.

Otherwise the high edges form a six-cycle. In cyclic order their colors are $`abcabc`$ or $`abacbc`$ up to renaming, rotation and reversal. Indeed if some color repeats at distance two, start with $`aba`$. The fourth color cannot be $`b`$ since that would leave adjacent copies of $`c`$, so the last three are forced. If no color repeats at distance two, equal colors are opposite.

Number the positions $`0,\ldots,5`$ on the cycle, starting with $`01`$ of color $`a`$. The low edges are the even and odd triangles together with the opposite pairs $`03,14,25`$. The latter have distinct colors $`p,q,r`$ respectively, since each vertex of the even triangle lacks a different low color on that triangle. Thus $`13`$ has color $`r`$ and $`35`$ has color $`q`$. In the case $`abacbc`$ the triangles $`013`$ and $`345`$ give complementary palettes $`\{a,p,r\}`$ and $`\{b,c,q\}`$ at vertex 3.

In the case $`abcabc`$, give each position the group of its missing high color and its parity bit. Opposite positions have the same group and different bits. Label the low colors by the groups of their corresponding opposite pairs. Then the edge within a group has its low color. Between different groups the color has the remaining group, high for different bits and low for equal bits. This is exactly $`W_6`$ below, including the high diagonal colors.

We use the following two counting observations in the remaining cases.

* There are $`o(d^2)`$ triangles with a complementary palette occurring $`\Omega(d^2)`$ times at one of their vertices, for any fixed positive implied constant. Indeed each has that many completions and a bowtie has just two triangles.
* If each edge of a specified kind gives $`\Omega(d)`$ such triangles, there are $`o(d)`$ edges of that kind. Each triangle contains only three edges.

For **any** vertex $`x`$, take the profile of its colors to the six classes, with counts divided by $`d`$. Positive proportions refer to limits along subsequences. The limiting profiles are doubly stochastic, and any conclusion that every such profile is in a finite list holds uniformly up to $`o(d)`$ errors in each row, by passing to a subsequence of violating vertices. After assigning one of the listed rows to each vertex, typical vertices keep their rows and class sizes change by $`o(d)`$ at most.

## The case of ten palettes

Write zero for the common diagonal color. Any rainbow triangle using zero and touching a typical vertex has an abundant complementary palette there. Every profile must send zero to one entire class. Otherwise zero reaches two different classes in positive proportions. Take a third class receiving a positive proportion of some nonzero color from $`x`$. Its table edges to the first two classes have different nonzero colors, giving $`\Omega(d^2)`$ forbidden triangles at $`x`$ together with typical vertices. This contradicts the first counting observation.

If $`x`$ sends zero to a full class, then its other colors agree with that class's row by the same argument with two classes. Assign all vertices accordingly. A zero edge between two different assigned classes now gives $`\Omega(d)`$ forbidden triangles with typical vertices from any third class, since its edges to the two classes have different nonzero colors. One assigned class has size at most $`d`$, and every vertex in it needs an outside zero edge. This gives at least $`d-o(d)`$ such edges, contradicting the second counting observation.

## The table $`W_6`$

Label classes by pairs $`(i,b)`$ with $`i\in\{0,1,2\}`$ and $`b\in\{0,1\}`$. Use colors $`i_t`$ with the same ranges, calling $`i`$ their group and $`t`$ their bit. Bit zero is low and bit one is high. In group indices use arithmetic modulo three and in bits addition modulo two. The table color between $`(i,b)`$ and $`(j,c)`$ is
```math
 (-i-j)_{b+c+\mathbf 1_{i=j}}.
```

The palettes in the table are exactly

1. the four transversals, one color of each group, with even bit sum,
2. a full pair $`k_0,k_1`$ and a singleton $`i_0`$ for any $`i\ne k`$.

Indeed triples from three groups give the first type and triples from two groups give the second. Every transversal of even bit sum occurs through every class, since fixing one bit still leaves both other bits free. A palette of the second type occurs through each class outside group $`k`$, using two vertices in group $`i`$ of opposite bits and one in the remaining group. These ten palettes have no complementary pair.

When testing the profile of $`x`$ against two **distinct** ordinary classes, any rainbow triangle so prescribed must have a palette in this list. Otherwise an odd transversal has an abundant complement at either typical endpoint. A full pair and a high singleton have a complementary palette with a full pair from the remaining group. At least one typical endpoint lies outside that remaining group. In fact if both were in it, their joining edge would be from the remaining group, absent from the triangle. Thus any violation with positive proportions gives $`\Omega(d^2)`$ triangles contradicting the first counting observation.

### The eight possible profiles

By the doubly stochastic matrix theorem every limiting profile is a convex combination of permutations in its support. We first determine such a permutation. Denote its three positions receiving high colors by $`H`$. Among the six classes, the high edges on distinct classes form a six-cycle, joining opposite bits from different groups. For any two positions in $`H`$ the two assigned high colors are distinct. Their joining edge in the table must be low of the third group, or one of those two high colors, by the list of allowed palettes.

If $`H`$ contains no high edge it consists of the three positions with a common bit. The low edges on these positions force each assigned high color to have its own position's group. The two positions receiving the same color group, one high and one low, cannot be joined by a high edge of another group. Thus each low also has its own position's group. This gives the two additional rows
```math
 X_c(i,b)=i_{b+c}\qquad(c=0,1).
```

Otherwise permute groups and flip all position bits if needed so that two high positions are $`A=(0,0), B=(1,0)`$, and the third is either $`(0,1)`$ or $`(2,1)`$. These symmetries preserve the table up to relabeling groups in the colors.

* Suppose the third is $`C=(0,1)`$. The low edges $`AB,AC`$ force the assigned high groups at $`A,B,C`$ to be $`1,0,2`$, respectively. For the remaining positions $`D=(1,1)`$, $`E=(2,0)`$, $`F=(2,1)`$, the high edge $`AD`$ of group 2 forces the low at $`D`$ to have group 0. Either other choice gives a full pair and a high singleton. The high edge $`CE`$ of group 1, together with the assigned high of group 2 at $`C`$, also forces group 0 at $`E`$. This contradicts distinctness.
* Suppose the third is $`C=(2,1)`$. The low edge $`AB`$ forces group 2 at $`C`$. The high edges $`AC,BC`$ then force groups 1 and 0 at $`A,B`$. The edges from $`A`$ to $`(1,1)`$ and from $`B`$ to $`(0,1)`$ have high color $`2_1`$, forcing the lows there to have groups 0 and 1, respectively. The last low is $`2_0`$. This is the ordinary row for $`(2,1)`$.

No two different permutations on this list can occur together in a profile. All pairs differ in at least four positions. If their relative permutation has two or more nontrivial cycles, switching the choices on a shortest such cycle gives another permutation in the support differing in at most three positions, impossible. For clarity, the two additional rows differ by three bit swaps. An ordinary row and an additional row induce on the groups an interchange of two groups, and on those two groups they either preserve both bits or flip both, giving two transpositions on the four involved positions. Two ordinary rows of the same group differ by three bit swaps. Two ordinary rows of different groups with equal bits differ by a three-cycle on groups with two bit flips along it, hence by two three-cycles on positions. The remaining case is two ordinary rows of different groups and opposite bits. Using the first row at its own position and the second row at its own gives two different high colors and a joining edge high of the third group, forbidden. This proves the profile assertion.

### Counting high edges

After the assignment, ordinary vertices follow their assigned rows to all original classes up to $`o(d)`$ errors. An ordinary vertex in this sense may originally have been exceptional. It still has $`\Omega(d^2)`$ triangles of each palette prescribed through its assigned class, by using typical vertices in the other two classes. The remaining vertices have rows $`X_0,X_1`$.

Except for $`o(d)`$ edges in total, a high edge with an ordinary endpoint $`(i,b)`$ can only go to

* another ordinary vertex of the same class,
* an ordinary vertex in a different group with the opposite bit,
* a vertex of row $`X_{1-b}`$.

To check this, we exhibit for each other possibility a third typical class giving a forbidden triangle, with an abundant complement at an ordinary vertex of that triangle. It supplies $`\Omega(d)`$ witnesses, so the second counting observation applies.

1. The two ordinary endpoints have the same group $`i`$ and opposite bits. Use a third group $`j\ne i`$ so that the remaining group $`k`$ differs from the group of the high edge. The other two edges give both colors of $`k`$. The complement has a full pair from a single group, so at least one of the two groups $`i,j`$ sees it abundantly.
2. Two ordinary endpoints have different groups $`i,j`$ and the same bit. If the high color has the third group, any typical vertex of that group gives an odd transversal. If the high color is $`i_1`$, use a typical vertex in group $`i`$ with bit opposite to the endpoints. The other two colors are $`i_0`$ and the high color of the third group. The complement occurs abundantly in group $`i`$. The case $`j_1`$ is symmetric.
3. An ordinary endpoint $`(i,b)`$ meets a vertex of row $`X_b`$. If the high color is $`i_1`$, use a typical vertex in any different group to give an odd transversal. If it is $`j_1`$ with $`j\ne i`$, use a typical vertex of group $`i`$ with bit $`1-b`$. This gives the pair $`i_0,i_1`$ and $`j_1`$, with the complement abundant in group $`i`$.

Write $`n_{ib}`$ for the six assigned ordinary class sizes and $`m_b`$ for the sizes of the additional rows. In each ordinary class we can choose a vertex incident to none of the $`o(d)`$ exceptional high edges. Its $`3d`$ high neighbors satisfy
```math
 3d\le n_{ib}-1+\sum_{j\ne i} n_{j,1-b}+m_{1-b}.
```
Sum over all six classes. The right side is
```math
 3\sum_{i,b} n_{ib}-6+3(m_0+m_1)=3(6d+1)-6=18d-3,
```
whereas the left side is $`18d`$. This contradiction proves the lower bound.

## Sharpness

Take $`d`$ ordinary vertices per class in $`W_6`$ and an extra vertex $`w`$. Each ordinary vertex needs one more edge in the high color of its own group. In each group choose half the vertices of each bit and change a matching pairing these chosen halves from the low to the high color of the group. Join the matched vertices to $`w`$ in the low color of the group and the unmatched ones in its high color. This gives every required degree. A bowtie must use $`w`$ or one of the $`3d/2`$ changed edges since the original palette list has no complementary pair. Each condition gives $`O(d^4)`$ choices altogether, as required.

## Review and scope

Two independent internal AI readers checked the written argument, assuming the cited Latin cut bound, on 27 December 2026. They checked the ten-palette case, the eight possible profiles, the exclusion of mixtures, the high-edge count and the matching construction in a draft at SHA-256 `19f72a73011ba20f38b8c23779430aeda4386faa01eb660e764d89c568a685bc`. Both then checked the new hand classification at SHA-256 `033c7a217dd18b9c9051b575baaaadf221a00b48bf5c52dc7c6552f182779202`. Neither found a gap. This note and math formatting followed review.

The proof uses no computer enumeration. No external refereeing or Lean verification is claimed. The bowtie question for general balanced colorings remains open.
