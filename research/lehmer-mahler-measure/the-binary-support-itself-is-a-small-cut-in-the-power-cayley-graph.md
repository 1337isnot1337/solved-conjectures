# The binary support itself is a small cut in the power Cayley graph

Take a nonempty indexed list $`a_1,\ldots,a_n`$ in a finite abelian group. Let $`A`$ be its set of binary subset sums and $`Y=|A|`$. In the undirected additive Cayley graph with the $`2n`$ equally weighted labels $`\pm a_i`$, the support itself has outgoing conductance

```math
\Phi(A)=\frac{1}{nY}\sum_{i=1}^n |(A+a_i)\setminus A|
        \le \frac{\log_2 Y}{2n}.                                      \tag{1}
```

The formula counts repeated labels with multiplicity. Either sign has the same number of outgoing edges. In particular, if $`n=\lceil\log_2 p\rceil`$ and the ordinary powers of a multiplier in $`\mathbb F_p`$ have at most $`p^\delta`$ binary sums, these very sums give a set of size at most $`p^\delta`$ and conductance at most $`\delta/2`$. The argument applies at each prime and each multiplier individually, so any bound on primes admitting such cuts also bounds the primes admitting such a slow multiplier, with the same eligibility condition. [The additive and affine graphs for binary sums](which-graph-measures-growth-of-binary-sums-in-a-prime-cycle.md)

## Counting internal edges in the binary cube

For each sum choose its lexicographically first word in a fixed order of the sites, giving a family $`F\subseteq\{0,1\}^n`$ of size $`Y`$. Its restriction to any set of coordinates is a family of canonical words there. Indeed, a smaller representation on those coordinates could be substituted in the original word, keeping all other bits fixed. Thus distinct projected words have distinct sums on the retained sites.

Write $`B_i`$ for the binary sums omitting site $`i`$ and $`e_i`$ for the number of internal edges of $`F`$ in that direction. Deleting coordinate $`i`$ identifies one pair per such edge. Hence $`|B_i|\ge Y-e_i`$. Also $`B_i\subseteq A\cap(A-a_i)`$, since either value of the omitted bit is allowed. It follows that $`|(A+a_i)\setminus A|\le e_i`$.

A binary family of size $`Y`$ has at most $`Y\log_2 Y/2`$ internal edges. To see this, slice by a coordinate into sizes $`u\ge v`$. The two slices contribute their own internal edges and at most $`v`$ edges join them. The induction closes because binary entropy satisfies $`h_2(t)\ge2t`$ for $`0\le t\le1/2`$, by concavity, applied at $`t=v/(u+v)`$. Summing the preceding directional bounds now proves (1).

Equality in the cube bound requires a subcube. In the induction, equality in the entropy bound forces either $`v=0`$ or equal slice sizes, and in the latter case all joining edges must occur, making the two slices identical. In $`\mathbb F_p`$, if $`A`$ is proper and every label is nonzero, every directional boundary is nonempty. Thus equality in (1) forces the subcube to use every coordinate, so $`Y=2^n`$. In that case $`A=B_i\sqcup(B_i+a_i)`$ for each $`i`$, and equality holds exactly when $`B_i\cap(B_i+2a_i)=\varnothing`$ for every $`i`$.

## A common interior for many jumps

For a set of sites $`J`$, let $`S_J`$ be their binary sums and $`I(J)=\bigcap_{b\in S_J}(A-b)`$. This counts the start points from which **every** sum on $`J`$ stays in $`A`$. Always $`S_{J^c}\subseteq I(J)`$. Let $`W`$ be uniform on $`F`$ and put $`h_i=H(W_i\mid W_1,\ldots,W_{i-1})`$, with entropy in nats. By the entropy chain rule, $`\sum_i h_i=\ln Y`$. Projection onto $`J^c`$ has entropy at least $`\sum_{i\notin J} h_i`$, since fewer coordinates condition each retained bit. Canonicality therefore gives, for every fixed mask,

```math
\frac{|I(J)|}{Y}\ge \exp\!\left(-\sum_{i\in J}h_i\right).
                                                                    \tag{2}
```

For instance, among the $`n-m+1`$ nonwrapping intervals of $`m`$ consecutive power indices, the average of $`\ln(Y/|I(J)|)`$ is at most $`m\ln Y/(n-m+1)`$. Thus if $`m=o(n)`$ and $`m\ln Y=o(n)`$, a proportion tending to one of these intervals admit a proportion tending to one of $`A`$ as start points for their entire binary cube.

When $`J`$ includes each site independently with probability $`\theta`$, for every $`0\le\theta\le1`$ one has

```math
\mathbb E_J\frac{|I(J)|}{Y}\ge (1-\theta/2)^{\log_2 Y}.                \tag{3}
```

In fact for any nonempty binary family $`F`$, the expected size of its projection on an independently retained $`q`$-fraction of the coordinates is at least $`|F|^\beta`$, where $`\beta=\log_2(1+q)`$. At $`q=0,1`$ this is immediate. For $`0\lt q\lt1`$, split into slices of sizes $`u\ge v`$. When the slicing coordinate survives, their projections count separately. When it is erased, the projection of their union counts and the union has size at least $`u`$. Induction gives at least $`u^\beta+qv^\beta\ge(u+v)^\beta`$. For the last inequality put $`r=v/u`$. The function $`1+q r^\beta-(1+r)^\beta`$ vanishes at zero and one, and its derivative changes sign only from positive to negative because $`(r/(1+r))^{1-\beta}`$ is increasing. Take $`q=1-\theta`$ and use $`|I(J)|\ge |S_{J^c}|\ge|\pi_{J^c}F|`$ to obtain (3). In particular if $`\ln Y=o(n)`$ and $`Y\to\infty`$, sampling on average $`n/\ln Y`$ directions leaves a fraction bounded away from zero in mean as common start points.

## Two calibrations by actual power lists

For $`a_i=3^{i-1}\bmod p`$ and $`p>3^n`$, the set $`A`$ consists of the $`n`$-place ternary integers with digits zero or one. Adding $`a_i`$ stays in $`A`$ precisely when bit $`i`$ is zero. The endpoints in $`I(J)`$ are precisely the words that have zero bits throughout $`J`$. Thus (1), (2) and (3) are all equalities, including every fixed mask and every sampling density.

For $`a_i=2^{i-1}\bmod p`$ and $`2^{n+1}\le p`$, one again has $`Y=2^n`$, but $`A=[0,2^n-1]`$ has $`\Phi(A)=(1-2^{-n})/n`$. Even when $`n`$ is a fixed fraction of $`\log_2 p`$, the support's own conductance can tend to zero while its binary growth rate is maximal. A small support always supplies the cut in (1). Deducing a small support from a cut requires further information.

## What any cut bounds in the opposite direction

Now let $`C`$ be any nonempty set in the same group, $`k=|C|`$, $`e_i=|(C+a_i)\setminus C|/k`$, and $`E=\sum_i e_i=n\Phi(C)`$. For every $`0\lt q\le1`$ one has

```math
Y^{\log_2(1+q)}\le k\prod_{i=1}^n(1+qe_i).
                                                                    \tag{4}
```

Indeed the different-summands Plünnecke inequality gives $`|S_K|\le k\prod_{i\in K}(1+e_i)`$ for each retained mask $`K`$. Sample each site independently with probability $`q`$ and average. The projection bound in (3) gives $`\mathbb E|S_K|\ge Y^{\log_2(1+q)}`$. At $`q=1`$ this recovers the full product bound. Taking $`q=\min(1,\sqrt{\ln k/E})`$ when $`k>1`$ and $`E>0`$, and using $`\ln(1+q)\ge q/(1+q)`$, gives $`\ln Y\le(\ln2)(E+O(\sqrt{E\ln k}+\ln k))`$. [Different-summands bound and its proof](how-many-power-jumps-can-stay-inside-a-small-set.md#the-whole-digit-sumset-from-one-cut)

A choice of retention probabilities depending on the individual jumps gives the stronger estimate

```math
         \ln Y\le (\ln2)\,E+
         \left(3-\frac1{\ln2}\right)\ln k.                             \tag{5}
```

To prove it, compress the representative family $`F`$ downward in each coordinate. Each compression moves a word from bit one to bit zero when the latter word is absent, keeping the other bits fixed. It preserves size, preserves downward closure in previously compressed coordinates, and can only decrease the cardinality of a projection onto any $`K`$. For the last assertion, erasing the compressed coordinate leaves that projection unchanged. When the projection retains it, its zero slice becomes the union of the old slices and its one slice is contained in their intersection. Write $`F'`$ for the resulting downward-closed family. For each $`D\in F'`$, its projection onto $`D`$ realizes all $`2^{|D|}`$ patterns. The original family therefore does also, so $`D`$ is dissociated by canonicality.

Every such $`D`$ satisfies $`\sum_{i\in D}(1-e_i)\le\log_2 k`$. To check this, start with a uniform point of $`C`$, and add an independent fair bit in each direction of $`D`$. The resulting entropy is at least $`|D|\ln2`$ by conditioning on the starting point. For a single bit added to the uniform law on $`C`$, the entropy increase is exactly $`e_i\ln2`$: both choices are equally likely on the common part of the translates, and the output identifies the bit on the rest. Independent noise from the other bits can only decrease the information the output reveals about this bit. Adding these entropy increments gives the claim.

Put $`v=\exp(1)/4`$. Retain site $`i`$ independently with probability $`p_i=v^{1-e_i}`$. Since $`F'`$ is downward closed, its projection counts exactly the members $`D\in F'`$ contained in the retained mask. Their respective inclusion probabilities are at least $`v^{\log_2 k}`$. Comparing with the different-summands bound gives

```math
       Y v^{\log_2 k}\le\mathbb E|S_K|\le k\prod_i(1+e_i v^{1-e_i}).
```

For $`0\le u\le1`$ the logarithm of $`(2^u-1)/u=\int_0^{\ln2}\exp(ut)\,dt`$ is convex, with the value at zero taken by continuity. Its tangent at one has value zero and slope $`2\ln2-1`$, giving $`1+u v^{1-u}\le2^u`$. Substitute to obtain (5). In particular $`\ln Y\le(\ln2+o(1))E`$ whenever $`\ln k=o(E)`$, uniformly in the list and in the cut.

The coefficient $`\ln2`$ is sharp even for lists of distinct nonzero residues with small average escape. Take $`n=\lceil\log_2p\rceil`$, $`k=n^3`$, $`C=[0,k-1]`$, and an integer $`m`$ with $`\ln n=o(m)`$ and $`m\le n/2`$. Use the $`n-m`$ labels $`1,\ldots,n-m`$ followed by $`k2^j`$ for $`0\le j\lt m`$. The latter all give disjoint translates, while the other boundary fractions sum to $`O(n^2/k)`$. They give $`E=m+o(1)`$ and $`2^m\le Y\le (1+n^2)2^m`$. Taking $`m=o(n)`$ makes the average escape tend to zero. This example uses two different kinds of labels. For a single geometric list at the same width, the base-two example with an interval of size $`\exp(o(n))`$ gives $`E=n-o(n)`$ and $`Y=p`$, attaining the coefficient at the high-escape end.
