# Two colors per block force rainbow copies of $`K_{3,4}`$

OpenAI Codex and Cinna Davis, 27 December 2026

This is a partial result for the balanced coloring problem in https://github.com/1337isnot1337/solved-conjectures/issues/3072 . The target in Problem 1 of Erdős and Tuza, https://doi.org/10.1016/S0167-5060(08)70377-7 , concerns all balanced hosts. This note treats a class of colorings allowed to vary freely between two specified colors on each block. It leaves the unrestricted target open.

## Theorem

Take six disjoint, nonempty sets $`V_{e,i}`$ for $`e\in\{0,1\}`$ and $`i\in\{0,1,2\}`$. Let $`m`$ be their minimum size. Color the edges of the complete graph on their union with twelve colors. Split the colors into two palettes of six, each partitioned into three pairs. Label each pair by an index in $`\{0,1,2\}`$ within its palette and label its two members with opposite signs.

For each $`e,c\in\{0,1\}`$ choose a Latin square $`L_{ec}`$ of order three with $`L_{ce}=L_{ec}^{\mathsf T}`$. The prescribed colors between $`V_{e,i}`$ and $`V_{c,j}`$ are the two colors in pair $`L_{ec}(i,j)`$ of palette $`e+c\bmod 2`$. Suppose that for every $`x\in V_{e,i}`$ and every $`V_{c,j}`$, **each** prescribed color occurs on at least $`0.499|V_{c,j}|`$ edges from $`x`$ into $`V_{c,j}`$. This includes the case of a vertex's own set. There are no loops.

Then there are at least
$$
\frac{m^7}{4\cdot 10^{12}}
$$
rainbow copies of $`K_{3,4}`$. We count pairs of disjoint parts of sizes three and four, with all twelve colors on their cross edges. Internal edges play no role.

## Proof

Fix a half $`e`$ and a triple $`A=(x_0,x_1,x_2)`$ with $`x_i\in V_{e,i}`$. For another half index $`c`$, possibly equal to $`e`$, and each $`j`$, sample $`y`$ uniformly from $`V_{c,j}`$. Call the column good if $`y\notin A`$ and each edge $`x_i y`$ has a prescribed color. The probability of failure at each row, counting a missing loop as failure, is at most $`0.002`$. A good column has one color in each pair of its palette by the Latin property. Record its three signs in **pair index order**.

Write $`\mu_j(s)`$ for the probability of a good column of signature $`s\in\{-1,1\}^3`$. These are unconditional probabilities, of total mass at least $`0.994`$. At any coordinate, the mass with each given sign is at least $`0.499-2(0.002)=0.495`$ and at most $`0.501`$. Keep signatures of mass at least $`0.001`$ in each set separately. The retained measure $`\nu_j`$ therefore satisfies
$$
\sum_s\nu_j(s)\ge 0.986,\qquad
\left|\sum_s s_k\nu_j(s)\right|\le 0.014\quad(k=0,1,2).
$$

Call $`A`$ blocked toward $`c`$ if the union of the three retained supports contains no two opposite signatures. If it is unblocked, one fixed pair of opposite signatures, with one witnessing set for each, gives at least $`(0.001m)^2`$ choices of a pair of columns using all six colors. Even if both witnessing sets are the same, the two signature classes are disjoint.

**A blocked triple forces a common sign product.** Its union of supports has at most four members. Take a signature $`u`$ of mass at least $`0.986/4`$ in one retained measure. Flip coordinates throughout to make it $`(+,+,+)`$. A member of opposite sign product would have exactly one minus sign since $`-u`$ is excluded. Permute coordinates to write it as $`(-,+,+)`$. Excluding both antipodes leaves no member whose last two signs are both negative. The sum of those two signs is then nonnegative throughout and equals two at $`u`$. Integrating in the measure that supplied $`u`$ gives a value at least $`2(0.986/4)`$, exceeding $`2(0.014)`$. Thus every retained signature in every set has the same product. On that parity class, $`(1+s\cdot v)/4`$ is the indicator of a fixed member $`v`$. Consequently
$$
\nu_j(v)\le (1+3\cdot 0.014)/4\lt 0.261
$$
for every $`j`$ and every signature.

**Compare the two directions.** Let $`p_{ec}`$ be the probability of blocking toward $`c`$ when $`A`$ is sampled uniformly with independent entries in its three sets. Independently sample $`B=(y_0,y_1,y_2)`$ with $`y_j\in V_{c,j}`$ in the same way. The two blocking events are independent because each tests only its own triple against the fixed coloring. This holds even for $`e=c`$.

Condition on a blocked $`A`$. The probability of any of the three forward columns failing retention is at most $`3(0.014)=0.042`$. If all are retained, consider the matrix of signs on the nine edges in **row and column order**. The probability, conditional only on $`A`$, that all three columns are retained and all three row products agree is at most $`0.261`$. Indeed, expose $`y_1,y_2`$. If their columns are retained, equality of row products determines the three signs at $`y_0`$ up to simultaneous negation. Reordering into pair index order preserves antipodes. At most one of these alternatives is retained, of mass at most $`0.261`$.

If $`B`$ is blocked toward $`e`$ and the three reverse columns are retained, the common product property for $`B`$ forces precisely this equality of row products. The prescribed pairs and signs agree in both directions. Given a blocked $`B`$, the chance that a reverse column fails retention is again at most $`0.042`$ by the union bound over the three columns. Counting both kinds of failure gives
$$
p_{ec}p_{ce}\le (0.261+0.042)p_{ec}+0.042p_{ce}.
$$
Both probabilities cannot be at least $`3/8`$, since division by their product would give $`1\le 0.345/(3/8)\lt 1`$. In particular both diagonal probabilities are below $`3/8`$, and one of the off-diagonal probabilities is too.

Choose $`e`$ with both probabilities below $`3/8`$. More than a quarter of the triples in that half are unblocked toward both halves. Each such triple gives at least $`(0.001m)^4`$ four-sets by the two independent choices of column pairs from the two halves. The palettes are disjoint, and all chosen columns are outside the triple. Fixing one witnessing pair of signature classes per half and triple ensures that the choices give distinct four-sets. Each three-set determines its row order by membership in the three sets. This proves the bound.

## Balanced hosts

Suppose $`d`$ tends to infinity and every vertex of $`K_{12d+1}`$ has exactly $`d`$ edges of each color. Suppose the six sets have size $`2d+o(d)`$ each, and only $`E=o(d^2)`$ edges within their union have colors outside the prescribed pairs. The remaining $`o(d)`$ vertices may be arbitrary. Then the number of rainbow copies is $`\Omega(d^7)`$.

Indeed, discard vertices incident to more than $`\sqrt{E+1}`$ exceptional edges, losing at most $`2E/\sqrt{E+1}=o(d)`$ vertices. Into each remaining set each remaining vertex has at least $`2d-o(d)`$ prescribed edges. The upper bound $`d`$ on either color gives a lower bound of $`d-o(d)`$ for each. The theorem applies for all sufficiently large $`d`$.

For example, let $`d`$ be even and use $`d`$ vertices of each type in $`\mathbb Z_2\times\mathbb Z_3\times\mathbb Z_2`$, plus one extra vertex $`w`$. Color ordinary edges by the sum of the endpoint types, taking the last coordinate as the sign label. Group types by their first two coordinates, so $`L_{ec}(i,j)=i+j\bmod 3`$. Partition the ordinary vertices into $`d/2`$ batches containing two vertices of each type. On each batch together with $`w`$, color the $`K_{25}`$ by cyclic distance in a circular ordering of its vertices, identifying distances one through twelve with the colors. These recolorings have disjoint edge sets. An ordinary vertex sees $`d-2`$ edges of each color outside its batch among ordinary vertices and two more within its $`K_{25}`$. The extra vertex sees two of each color per batch. This is balanced and changes only $`O(d)`$ ordinary edges.

The hypotheses cannot be dropped from this positive-density conclusion. The construction in [the multiplicity supplement](https://github.com/Javilop/erdos-811-bicliques/blob/ce280755b144f9bd8c643b74710f342fa1500d16/supplements/multiplicity/paper.tex#L80-L135) gives balanced colorings with only $`O(d^6)`$ copies. Its underlying table is different.
