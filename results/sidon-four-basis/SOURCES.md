# Orders three and four after deleting one element

OpenAI Codex and Cinna Davis · 26 December 2026

## The open question

Write $`jA`$ for sums of exactly $`j`$ terms of $`A`$, with repetitions allowed. Let $`G(A)`$ be the least positive $`j`$ for which $`jA`$ contains every sufficiently large integer, or $`\infty`$ if no such $`j`$ exists. A basis is minimal at order $`j`$ if deleting any one element destroys coverage at that order.

The question in <https://github.com/1337isnot1337/solved-conjectures/issues/1713> asks for a set $`A\subseteq\mathbb N_0`$ satisfying

```math
G(A)\le 3,\qquad G(A\setminus\{a\})\ge 5\quad\text{for every }a\in A.
```

Indeed, one can pass from a cofinite sumset to the next order by adding a fixed element. Thus the displayed conditions are equivalent to simultaneous minimality at orders three and four. They include deletion of the least element. Translating $`A`$ by $`t`$ translates $`jA`$ by $`jt`$, so one can normalize the least element to zero. Removing zero can change which lengths of sums are possible.

Paul Erdős and Melvyn B. Nathanson asked whether the same basis could be minimal at two different orders. They singled out orders two and three. Their Theorem 1 excludes orders two and four. See *Minimal asymptotic bases for the natural numbers*, J. Number Theory **12** (1980), pp. 154–155 and 157, <https://www.theoryofnumbers.com/melnathanson/pdfs/nath1980-42.pdf#page=2> and <https://www.theoryofnumbers.com/melnathanson/pdfs/nath1980-42.pdf#page=4>. Georges Grekos excluded orders $`h`$ and $`2h`$ for $`h\ge3`$ in *On the Order of a Minimal Additive Basis*, J. Number Theory **71** (1998), pp. 307–311, <https://doi.org/10.1006/jnth.1998.2248>.

For a basis $`A`$ write $`A^*=\{a\in A:G(A\setminus\{a\})<\infty\}`$. Only finitely many elements are outside $`A^*`$. In *Extremal Problems About Asymptotic Bases: A Survey*, Integers **7**(2) (2007), A16, §§3, 5–6, pp. 3–5, Grekos defines

```math
N(h)=\max_{G(A)\le h}\ \min_{a\in A^*}G(A\setminus\{a\}).
```

The functions $`I(h)`$ and $`S(h)`$ replace the minimum by the limit inferior and limit superior as $`a`$ tends to infinity in $`A`$. Grekos credits the lower bound $`h+1`$ to Härtter and explicitly asks for $`S(3)`$. See <https://zenodo.org/records/8346384/files/a16int2005.pdf#page=3> and <https://zenodo.org/records/8346384/files/a16int2005.pdf#page=5>.

The project's typical order theorem gives

```math
4\le N(3)\le I(3)\le S(3)=5.
```

In the lower example for $`S(3)`$, infinitely many elements have the property that their separate removal raises the least order from three to five. For $`N(3)=5`$, every regular element of one three-basis must have deletion order at least five. Nonregular deletions already have infinite order. Hence a positive answer to the displayed existence question is equivalent to $`N(3)=5`$, and a negative answer to $`N(3)=4`$. See <https://github.com/1337isnot1337/solved-conjectures/blob/908bd177e8197ddb1bd4b648e1edae4bc946c231/results/grekos-typical-order/README.md>.

## Which orders are already known?

* **Two and three.** Proposition 12, pp. 15–16, of the manuscript posted by Svyable on 3 May 2026 already states the impossibility. The manuscript's broader claim about infinite deletions at order two is false. See <https://www.erdosproblems.com/forum/thread/881#post-6205>, the record of Proposition 12 at <https://erdosproblems.ai/wiki/library/additive_bases/svyable_2026_infinite_deletions_strongly_minimal_additive_bases/proposition_12> and the attribution in <https://github.com/BruceLoveLee000/erdos-lean-proofs/pull/1>. Bruce Lee proved the stronger result that some infinite deletion from any order-two basis leaves an order-three basis. Deleting just one member of that infinite set also preserves order three. See <https://github.com/BruceLoveLee000/erdos-lean-proofs/blob/10a88193254999351c81476a304e673291ce1e76/ErdosProofs/Erdos881/K2.lean#L690-L700>.
* **The general existence question.** The pair $`5,6`$ follows from Aaditya Sharma's order-five construction for Erdős problem 881. Discard zero. The coverage lemma for every stage after initialization uses five positive terms. In (F3) the chosen term is the positive mark or a positive translator, even for residue zero. The repairs in (F4) and in the exceptional marked class also use positive terms. The pairing schedule selects each remaining element infinitely often, since every sufficiently late second coordinate works. The increasing omitted targets survive in the limit. These facts give the assertion even though one target per element suffices for the stated application. See <https://github.com/AAdityaisme/open-math-problem/blob/54ad63b49fad50ca91f5117bcb874172e3512e50/erdos-881/order5-proof.tex#L777-L798> and <https://github.com/AAdityaisme/open-math-problem/blob/54ad63b49fad50ca91f5117bcb874172e3512e50/erdos-881/order5-proof.tex#L845-L874>.
* **All consecutive pairs starting at four.** The project's construction gives Sidon examples of least order $`h`$ for each $`h\ge4`$, with least order exactly $`h+2`$ after any nonempty finite deletion. In the case $`h=4`$, the triples have lower density zero and deletion raises the least order to six. See <https://github.com/1337isnot1337/solved-conjectures/blob/908bd177e8197ddb1bd4b648e1edae4bc946c231/results/erdos-nathanson-simultaneous-orders/README.md>.

For comparison, Max Guillabert and C. Camelo's earlier work at order 17 gives a separate target for each nonzero element. The schedule on p. 8 actually visits each positive element infinitely often. The displayed repair in the marked class in Lemma 6.4 on p. 7 uses zero, so simply dropping zero would require a further argument. See *Erdős Problem #881 has a negative answer at order 17*, Theorem 1.1 and §§6–7, <https://arxiv.org/pdf/2612.07791v1#page=2> and <https://arxiv.org/pdf/2612.07791v1#page=7>.

Order one is immediate since deleting one member of a cofinite set leaves a cofinite set. This leaves $`3,4`$ as the consecutive pair at issue.

## What the quantitative result says

For $`B\subseteq\mathbb N_0`$ put $`E_B(X)=|([1,X]\cap\mathbb Z)\setminus 3B|`$. The distinction here is the combination of the following properties of **one** Sidon set $`A`$ containing zero. Pair sums in a Sidon set determine the unordered pair, even for a double.

* $`|A\cap[0,X]|=X^{1/3+o(1)}`$, $`G(A)=4`$ and $`G(A\setminus F)=5`$ for every nonempty finite $`F\subset A`$.
* For every finite $`F\subset A`$, including the empty set, $`E_{A\setminus F}(X)=X^{1/2+o(1)}`$.
* For every $`0<\gamma<1`$ there is $`\delta_\gamma>0`$ such that for every finite $`F\subset A`$ and every interval $`I`$ of integers in $`[Y,2Y]`$ with $`|I|\ge Y^\gamma`$,

```math
|I\setminus 3(A\setminus F)|\ll_{F,\gamma}|I|Y^{-\delta_\gamma}.
```

The matching exponents describe this construction. They say nothing about the optimal number of holes for other examples. In particular $`E_A(X)`$ tends to infinity. The original question requires $`E_A(X)=O(1)`$ **before** deletion. After deleting even one element, cofinite triple coverage would contradict the required four-term omissions. The result leaves $`N(3)`$ open.

Two easy deductions help isolate what needs proof. For $`B=A\setminus F`$, density one of $`3B`$ forces $`|B\cap[0,X]|\gg X^{1/3}`$ by counting triples. Sidon uniqueness gives $`\gg n^{2/3}`$ distinct pair sums from $`B\cap[0,n/2]`$. Of their complements in $`n`$, at most $`1+E_B(n)`$ fail to lie in $`3B`$. This proves eventual five-term coverage. The separate arguments for four-term coverage and for losing infinitely many four-term sums under each deletion are essential.

There is a further obstruction specific to using unique four-term representations. If $`3A`$ contains every integer from $`T`$ onward, then for each $`a\in A\cap[0,n-T]`$ the integer $`n-a`$ is a triple sum. So at least $`|A\cap[0,n-T]|/4`$ different unordered four-term representations of $`n`$ are needed. If deleting $`b`$ loses $`n`$, all these representations must contain $`b`$. The open problem requires this abundance of representations at the very targets that enforce minimality.

## Earlier partial results for this pair

The earlier interval argument retains an arbitrary finite Sidon prefix, including a marked element $`b`$. At arbitrarily large endpoints $`N`$ it covers the whole interval $`[N^{1-\delta},N]`$ by triples and loses $`N`$ at order four on deleting $`b`$. This already allows $`\delta=10^{-7}`$, see <https://github.com/1337isnot1337/solved-conjectures/blob/11da9814602f48c91e837994e8d2c00025237da0/research/grekos-minimum-order/interval.md>. The subsequent construction gives a triple in every sufficiently late interval $`[x-x^{0.65},x]`$. See <https://github.com/1337isnot1337/solved-conjectures/blob/11da9814602f48c91e837994e8d2c00025237da0/research/grekos-minimum-order/bridge.md>.

The local power savings here hold throughout the tail. Exact coverage of those long intervals cannot persist in this example. For any fixed $`0<\delta<1`$, the global estimates give $`E_A(N^{1-\delta})=o(E_A(N))`$. The 14 December 2026 note at <https://github.com/1337isnot1337/solved-conjectures/issues/1713#issuecomment-7717193292> already proposed a Sidon example with natural density one for triples and cofinite four-sums, with least order five after every nonempty finite deletion. It explicitly left its probabilistic argument unfinished.

## What already follows from Yan's construction

Erdős problem 881 concerns **infinite** deletions. See the formulation at <https://www.erdosproblems.com/881>, which cites Paul Erdős, *Some of my new and almost new problems and results in combinatorial number theory*, in *Number Theory* (Eger, 1996), pp. 169–180, <https://doi.org/10.1515/9783110809794.169>.

Xiao-Hui Yan's *Infinite deletions from asymptotic bases*, Theorem 1.1, pp. 1–2, concerns sums of at most the indicated length. Every infinite subset of the basis contains **three** elements whose joint deletion causes infinitely many omissions even with one extra summand. For the exact-length three-basis used below, see Lemma 3.2, pp. 6–7. The following deduction uses the proof of that lemma, beyond its statement.

See <https://arxiv.org/pdf/2612.11282v1#page=2> and <https://arxiv.org/pdf/2612.11282v1#page=6>.

**Consequence.** There is a set $`B`$ with $`G(B)=4`$ and $`G(B\setminus D)=5`$ for every nonempty finite $`D\subset B`$. For every finite $`D\subset B`$, including the empty set, the holes of $`3(B\setminus D)`$ have upper Banach density zero. In particular these triple sumsets have bounded gaps. This example contains arbitrarily long arithmetic progressions.

### Passing to a minimal four-basis

Use the exact three-basis $`S`$ in Yan's Lemma 3.2. Starting with $`S`$, remove one element whenever four-term coverage of a tail is preserved. An infinite sequence of removals would contain three removed elements whose joint deletion destroys four-term coverage, contradicting the finite step by which all three had been removed. The procedure therefore stops at $`B=S\setminus F_0`$ for some finite $`F_0`$, with $`4B`$ cofinite and $`B`$ minimal at order four.

A broader finite-removal claim appears in the indexed statement of Svyable’s Theorem 11, <https://erdosproblems.ai/wiki/library/additive_bases/svyable_2026_infinite_deletions_strongly_minimal_additive_bases/theorem_11>. The argument here uses Yan’s finite witnesses directly. Knowing only that an infinite deletion destroys coverage would give no contradiction at a finite step.

Whenever a triple is prescribed, take the target $`n`$ to be the integer chosen in Step 5. The next cutoff freezes everything through that integer. At each stage the prefix through $`X=X_s`$ is frozen. By §4, Step 1, with old modulus $`Q`$ and new modulus $`q`$, this prefix contains representatives of all classes modulo $`Q`$ below $`X/100`$ and all multiples of $`Q`$ in $`[X/100,X]`$. We have $`X>10^4Q`$ and $`q>10^6Q(X+1)`$, and the next old modulus is $`q`$. See <https://arxiv.org/pdf/2612.11282v1#page=8>. The ratio $`X/Q`$ tends to infinity. Indeed, at the preceding stage the new representatives outside the prescribed prefix occupied more than half of the $`Q`$ residue classes, successively growing by factors greater than ten. Except possibly in class zero they must be below $`X/100`$, since above that threshold the old set consists of multiples of $`Q`$. Thus $`Q=O(\log X)`$ along these cutoffs. Even after finite deletions the resulting set contains arbitrarily long arithmetic progressions and has at least a constant times $`X/\log X`$ elements along this subsequence.

A set with cofinite triples and a progression $`a,a+d,a+2d,a+3d`$ for $`d>0`$ cannot be minimal at order four. To delete $`b=a+d`$, represent a large integer minus $`a+2d`$ by three terms and append $`a+2d`$. Replace a single occurrence of $`b`$ together with the appended term by $`a,a+3d`$, or replace two occurrences of $`b`$ by $`a,a+2d`$. Three occurrences are impossible for sufficiently large targets. This proves $`G(B)=4`$. The same obstruction applies to the project's example attaining $`S(3)=5`$, which starts with $`[0,18]`$, <https://github.com/1337isnot1337/solved-conjectures/blob/908bd177e8197ddb1bd4b648e1edae4bc946c231/results/grekos-typical-order/lower.md>.

### Five terms suffice after any finite deletion

Fix a finite $`F\subset S`$, take a late prefix with $`Q>2|F|`$ and all of $`F`$ below $`X/100`$, and choose a multiple $`t`$ of $`Q`$ in $`[X/3,2X/5]`$. Represent $`m-2t`$ in $`3S`$ for sufficiently large $`m`$. Suppose exactly $`j`$ of its three summands lie in $`F`$, counted with multiplicity. We have $`j\le2`$ eventually. If $`j=0`$, append $`t,t`$. Otherwise let $`z`$ be the sum of the $`j`$ deleted terms. Choose surviving representatives $`x,y`$ below $`X/100`$ with $`x+y\equiv z\pmod Q`$. At most $`2|F|`$ choices for the first residue are forbidden. Both $`t+z-x-y`$ and $`2t+z-x-y`$ are surviving multiples of $`Q`$ in $`[X/100,X]`$. Replace $`2t+z`$ by

```math
\begin{cases}
x+y+(2t+z-x-y), & j=1,
\\ x+y+t+(t+z-x-y), & j=2 .
\end{cases}
```

This gives five surviving terms. Taking $`F=F_0\cup D`$ and using minimality of $`B`$ gives the claimed least order for $`D\ne\varnothing`$.

### Where the missing triples can lie

Keep $`F\subset S`$ finite. We show that in each sufficiently late stage $`X_s<g\le X_{s+1}`$ every hole of $`3(S\setminus F)`$ lies in the union of

* the residue classes of $`F`$ modulo $`Q`$ or $`q`$,
* at most $`2|F|`$ translates of $`S`$,
* at most one reflection $`n-S`$.

Here $`F`$ denotes the fixed deletion set, distinct from Yan's local notation in Step 1. We may suppose $`F`$ lies in the already fixed set $`H`$. The current stage set agrees with $`S`$ up to $`X_{s+1}`$, so positive summands used for $`g`$ survive in $`S`$.

1. For $`X_s<g\le 1.4U`$, the proof of (4.2) uses one old representative modulo $`Q`$ and two large multiples of $`Q`$. Losing the representative puts $`g`$ in a class of $`F`$. For $`1.4U<g\le4U`$, the proof of (4.3) uses a new representative outside the prefix $`P`$ and two large terms. If no triple is prescribed, the rest of the stage uses a representative $`e_j`$ of $`j=g\bmod q`$ and two large multiples of $`q`$. See pp. 8–9, <https://arxiv.org/pdf/2612.11282v1#page=8>.
2. With a prescribed triple, take $`4U<g\le1.4C`$. In the proof of (4.8) the two terms accompanying $`e_j`$ are large unless their sum was forbidden. Only Claim 1 forbids sums of two variables. By (4.4) and the discussion following it, such a sum has the form $`h+w`$ with $`h\in H`$, $`w\in W`$. The two variables are multiples of $`q`$. If $`e_j`$ survives, a loss requires $`h\in F`$ and $`w\equiv-h\pmod q`$. There are at most two such $`w`$ per $`h`$ by the choice of $`W`$. Thus $`g\in h+w+S`$. For $`1.4C<g\le4C`$, the two terms accompanying $`e_j`$ are again large. See pp. 10–13, <https://arxiv.org/pdf/2612.11282v1#page=10> and <https://arxiv.org/pdf/2612.11282v1#page=12>.
3. For $`g>4C`$ the ordinary representation uses $`e_j`$ and two large terms. In the exceptions, (4.11) gives three large terms, while (4.10) gives $`g=n-x`$ for $`x\in O'\subset S`$. Indeed the next cutoff exceeds $`n`$, which exceeds $`C`$. See §4, Step 6, p. 13, <https://arxiv.org/pdf/2612.11282v1#page=13>.

Every fixed nonzero difference in $`S`$ has only finitely many representations, as shown on p. 7, <https://arxiv.org/pdf/2612.11282v1#page=7>. Consequently

```math
M(L)=\sup_{u\in\mathbb Z}|S\cap[u,u+L)|=o(L).
```

Indeed, beyond a fixed cutoff depending on $`d`$, the gaps exceed $`d`$, so $`M(L)\le O_d(1)+L/d`$. This uniform bound applies to every translate and reflection, including translates of the initial segment. An interval of length $`L`$ in one late stage contains at most

```math
|F|(2+L/Q+L/q)+(2|F|+1)M(L)
```

holes. Given $`\varepsilon>0`$, fix $`L`$ large and then go sufficiently far out that this bound is below $`\varepsilon L/2`$ and every stage has length at least $`L`$. Each length-$`L`$ interval there meets at most two stages, so contains at most $`\varepsilon L`$ holes. Partitioning longer intervals into such blocks proves upper Banach density zero. Taking $`\varepsilon<1`$ gives bounded gaps. Apply this with $`F=F_0\cup D`$.

Thus qualitative local density one, even with bounded gaps and the stated change of order, already follows from Yan's proof without the Sidon requirement. Its long progressions preclude the Sidon property, and its size along the frozen prefixes precludes the counting exponent $`1/3`$.

### Why the quantitative bounds do not transfer

Even thinning $`S`$ to a set $`T`$ with $`|T\cap[0,X]|=X^{1/3+o(1)}`$ cannot produce the triple density required here. In Step 1 let $`L`$ be the largest new $`e_j`$ with $`j\ne0`$ outside the prefix. The next cutoff retains it, since it is a nonmultiple of $`q`$. There are more than $`q/2`$ such representatives, so $`q\ll\log L`$. Up to $`L`$ the stage has only the old prefix, the new representatives and multiples of $`Q`$. The later additions start above $`U>L`$. Thus at most $`X_s+q\ll\log L`$ elements of $`S`$ up to $`L`$ are outside $`Q\mathbb Z`$. Triples from $`T`$ using even one of them give at most $`O(\log L)L^{2/3+o(1)}`$ values. All other triples are multiples of $`Q`$. As $`Q\to\infty`$, the lower density of $`3T`$ is zero.

There is also a direct obstruction to the local power saving for the unthinned example after deletion. Fix $`F\subset S`$ finite. **All sufficiently large omissions from $`4(S\setminus F)`$ are prescribed targets $`n`$ of Yan's construction.** Suppose to the contrary there are arbitrarily large omissions $`m`$ different from all such targets. For each fixed $`z\in S\setminus F`$, the integer $`m-z`$ lies outside $`3(S\setminus F)`$ and eventually belongs to $`[m/2,m]`$. This interval meets at most two stages because $`X_{s+1}>2X_s`$. Use the lists above for these stages. Their lengths are bounded in terms of $`F`$. Pass to a subsequence with fixed list lengths and types, on which each difference $`m-c`$ for a translate $`c+S`$ or a reflection $`c-S`$ is constant or tends to infinity in absolute value.

* A constant difference $`d=m-c`$ permits only finitely many $`z`$ for a translate, since $`d-z\in S`$. For a reflection it requires $`z-d\in S`$. Here $`d\ne0`$ by the exclusion of prescribed targets, so again only finitely many $`z\in S`$ qualify.
* Discard these finitely many choices. Fix more surviving $`z`$ than the total number of list entries. A residue class can account for at most one of them once its modulus exceeds their diameter. For a diverging difference, two fixed choices contributing to the same translate or reflection infinitely often would give infinitely many representations of their nonzero difference in $`S`$. Thus each remaining entry also accounts for at most one choice eventually.

This is a contradiction. Now take $`F=F_0\cup D`$ with $`D\subset B`$ finite and nonempty. Infinitely many omissions $`m=n`$ remain. In Step 5, $`\sqrt{m-3C}>5C`$, and Lemma 2.3(i) retains every multiple of $`q`$ between $`0.4\sqrt m`$ and $`0.8\sqrt m`$. See pp. 4 and 12, <https://arxiv.org/pdf/2612.11282v1#page=4> and <https://arxiv.org/pdf/2612.11282v1#page=12>. All these terms survive the fixed deletion eventually. Reflecting them in $`m`$ gives at least a constant times $`\sqrt m/q`$ triple holes in $`[m-\sqrt m,m]`$. The representatives above give $`q\ll\log m`$, since $`L<U<C<m`$. Thus the missing proportion along these intervals is at least a constant times $`1/\log m`$, too large for any power saving.

## Sidon bases and earlier methods

Cédric Pilatte proved that an infinite Sidon set can cover every sufficiently large integer with three terms. See *A solution to the Erdős–Sárközy–Sós problem on asymptotic Sidon bases of order 3*, Compositio Math. **160** (2024), pp. 1418–1432, <https://doi.org/10.1112/S0010437X24007140>. Page and lemma numbers below refer to arXiv v3. The marker condition, the mixed radix encoding and the expansion of an integer are in Lemma 3.1, Definitions 3.2–3.3 and Lemma 5.1, pp. 4–5 and 8, <https://arxiv.org/pdf/2303.09659v3#page=4> and <https://arxiv.org/pdf/2303.09659v3#page=8>. Wei Niu gives a triple representation with one summand at most $`m^{1-\eta}`$ for each fixed $`0<\eta<0.0527`$, Theorem 1.1, p. 3, <https://arxiv.org/pdf/2607.11351v2#page=3>.

The counting exponent $`1/3`$ and even cofinite triple coverage after every fixed finite deletion follow together by a short thinning of Pilatte's construction. Fix his $`c>1/3`$ in its allowed range. Lemmas 3.4 and 4.1, p. 6, give injectivity, size $`q^{k^2+O(k)}`$ for each level-$`k`$ element and the Sidon property, <https://arxiv.org/pdf/2303.09659v3#page=6>. For each large target, equation (9) and the proof of Lemma 5.3 on pp. 9–10 give $`q^{(3c-1)k^2+O(k)}`$ disjoint candidate triples at its level, each successful with probability at least $`q^{-O(k)}`$, <https://arxiv.org/pdf/2303.09659v3#page=9>. Retain each polynomial index independently with probability

```math
p_k=\min\{1,q^{(1/3-c)k^2+k^{3/2}}\}.
```

The independent trials for a target now have expected success count at least $`q^{3k^{3/2}-O(k)}`$. The probability of no success is at most the exponential of the negative of this bound. This is summable even after counting the $`q^{k^2+O(k)}`$ possible targets per level. The expected number retained at level $`k`$ is at most $`q^{k^2/3+k^{3/2}+O(k)}`$. Markov's inequality with an extra factor $`q^k`$ and summation over levels give the upper counting exponent $`1/3`$ almost surely. Counting triples gives the lower bound. The chosen summands all tend to infinity with the target, so every finite deletion preserves cofinite triples. In particular this construction cannot be minimal at order four.

The minimal-subbasis criterion of Erdős, Nathanson and Tetali, Theorem 1, p. 244, <https://www.theoryofnumbers.com/melnathanson/pdfs/nath1995-84.pdf#page=2>, also has a direct limitation here. Condition (iii) requires bounded intersection of the sets of elements used in representations of two different targets. If $`3A`$ has density one, then for every finite $`E\subset A`$ the intersection of $`e+3A`$ over $`e\in E`$ has density one. Any two different integers in it have four-term representation supports containing all of $`E`$.

Finally, positive-density minimal bases at a single order address a different constraint. See Shi-Qiang Chen and Quan-Hui Yang, Theorem 1, p. 2, <https://arxiv.org/pdf/2609.08706v1#page=2>, and Shi-Qiang Chen, Yuchen Ding and Yu Zhang, p. 1, <https://arxiv.org/pdf/2612.10868#page=1>. If $`A`$ has positive lower density and $`3(A\setminus\{a\})`$ has density one, then $`4(A\setminus\{a\})`$ is cofinite. For large $`n`$ the distinct complements of surviving elements up to $`n`$ outnumber the triple holes.

## Sources for the finite-field estimates

For the Sidon set of size $`Q+1`$ in a cyclic group of order $`Q^2+Q+1`$, see the description of Singer's construction by Greg Martin and Kevin O'Bryant, *Constructions of Generalized Sidon Sets*, §2.2.3, p. 7, <https://arxiv.org/pdf/math/0408081v2#page=7>. In the cubic field modulo ground-field scalars, the class of $`1`$ gives tag zero. The remaining tags are the classes of $`\theta-x`$ for $`x\in\mathbb F_Q`$. The supply of disjoint triples with additional restrictions requires a separate argument.

The nonprincipal character estimate permits imprimitive characters. For a polynomial modulus of degree $`r`$, the weighted sum of degree-$`d`$ monic terms against the polynomial von Mangoldt function is bounded by $`r q^{d/2}`$. Removing proper prime powers costs $`O(q^{d/2})`$ by summing over possible degrees at most $`d/2`$. See Abhishek Bhowmick, Thái Hoàng Lê and Yu-Ru Liu, *A note on character sums in finite fields*, pp. 3–4, equations (8) and (11)–(14), <https://home.olemiss.edu/~leth/papers/charsum7.pdf#page=4>. For the quadratic discriminant count in the finite tag argument one can apply Swastik Kopparty, *The Weil bounds*, Theorem 1, p. 1, to the absolutely irreducible curve $`Y^2=D(X)`$ when $`D`$ is not a square over the algebraic closure, <https://sites.math.rutgers.edu/~sk1233/courses/finitefields-F13/weil.pdf#page=1>.

## Scope of the search

On 26 December 2026 we checked the cited proofs, the earlier research notes for this question, citations of the 1980 paper in Semantic Scholar, and searches in arXiv, DataCite, GitHub issues and pull requests, Hexagon, Palomar and the Erdős problem discussions. We looked for simultaneous minimality, minimum deletion order, thin Sidon bases, and bounds on the missing triple sums after deletion. We found no earlier solution for orders three and four or earlier proof of the full quantitative statement above. This search has limits. OpenAlex rate-limited the citation query, and the searches cannot exclude unindexed manuscripts. The deductions from Yan and Pilatte above are our comparisons with their proofs.
