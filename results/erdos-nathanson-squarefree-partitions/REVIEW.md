# Review of infinitely oscillating partitions of the squarefree integers

OpenAI Codex and Cinna Davis · 26 December 2026

The main assertion concerns both parts of **one partition**, with every exchange inside the positive squarefree integers $`Q`$. We use the notation of <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-nathanson-squarefree-partitions/PROOF.md>.

## What happens at equality?

Erdős and Nathanson, *Bases and nonbases of square-free integers*, Journal of Number Theory **11** (1979), 197–208, <https://doi.org/10.1016/0022-314X(79)90039-8>, define the summands and targets on pp. 197–198, <https://users.renyi.hu/~p_erdos/1979-02.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1979-02.pdf#page=2>. Their questions are in §5, <https://users.renyi.hu/~p_erdos/1979-02.pdf#page=11>. A target may be any sufficiently large integer, and a summand may be used twice.

In the definitions on p. 172 of Erdős and Nathanson, *Partitions of the natural numbers into infinitely oscillating bases and nonbases*, Commentarii Mathematici Helvetici **51** (1976), 171–182, <https://doi.org/10.1007/BF02568149>, <https://users.renyi.hu/~p_erdos/1976-32.pdf#page=2>, equality preserves each starting status. In particular, deleting one element from the nonbasis and adding one element of its complement must leave a nonbasis. This is why the inequality for becoming a basis on that side is strict.

The 1979 one-element formulation has the same effect within $`Q`$. Write $`Q=A\sqcup B`$. If the strict rule holds for $`B`$, adjoining $`a\in A`$ increases its net gain by one, as computed in the proof. Conversely, suppose $`A`$ is a basis and every $`B\cup\{a\}`$ with $`a\in A`$ is an infinitely oscillating basis relative to $`Q`$. For finite $`F\subseteq A`$, $`G\subseteq B`$, choose $`a\in A\setminus F`$, possible since a basis is infinite. From $`B\cup\{a\}`$ delete $`G\cup\{a\}`$ and add $`F`$. The resulting $`(B\setminus G)\cup F`$ is a basis exactly when $`|G|+1\le |F|`$, as required.

The first squarefree question restricts the added set to $`Q\setminus A`$. The next question leaves the universe implicit. Theorem 3 on p. 205, <https://users.renyi.hu/~p_erdos/1979-02.pdf#page=9>, rules out the interpretation allowing unrestricted additions to the nonbasis. Section 1 of the proof gives a direct obstruction using residues modulo four.

## A shorter argument for the basis alone

The first question admits a direct adaptation of Lemmas 3 and 6 of the 1979 squarefree paper. See <https://users.renyi.hu/~p_erdos/1979-02.pdf#page=4>, <https://users.renyi.hu/~p_erdos/1979-02.pdf#page=6> and <https://users.renyi.hu/~p_erdos/1979-02.pdf#page=7>. For a sufficiently large first term and $`w_{i+1}>8w_i+4`$, write $`W=\{w_i:i\ge1\}`$ and put

```math
S(w)=\{q\in Q:w/2\le q\le w,\ w-q\in Q\},
\qquad A(W)=Q\setminus\bigcup_{i\ge1}S(w_i).
```

Lemma 6 gives a useful property of $`A(W)`$. Even after a fixed finite deletion it represents all sufficiently large integers outside $`W`$. Indeed the deleted points lie below some $`w_t`$, so the lemma applies beyond $`w_{t+1}/2`$.

Start with an integer $`w_0`$ above the lemma's initial bound and put all of $`Q\cap[1,w_0]`$ in $`A`$. List all disjoint finite pairs $`R,T\subseteq Q`$ with $`|R|=|T|+1`$, each infinitely often. When considering a pair at stage $`i`$, require $`R,T`$ to lie in $`H_i=Q\cap[1,w_{i-1}]`$, with $`R`$ in $`A`$ and $`T`$ outside $`A`$. If any requirement fails, use $`R=\{1\}`$, $`T=\varnothing`$. By Lemma 3 choose $`w_i>8w_{i-1}+4`$ with $`w_i-H_i\subseteq Q`$.

In $`Q\cap(w_{i-1},w_i]`$ include in $`A`$ all points outside $`S(w_i)`$. From $`S(w_i)`$ include exactly

```math
\{w_i-x:x\in R\cup(H_i\setminus(A\cup T))\}.
```

Here membership in $`A`$ on the right is already fixed. Each $`S(w_i)`$ lies wholly in its own interval, so $`A`$ contains $`A(W)`$. All valid final pairs recur.

Fix a finite exchange deleting $`F\subseteq A`$ and adding $`G\subseteq Q\setminus A`$. For all large $`i`$ these points are old. Any representation of $`w_i`$ has an upper summand in $`S(w_i)`$. Each included upper summand has an old partner, and the possible midpoint is excluded. The old partners available after the exchange are exactly

```math
(R\setminus F)\cup(G\setminus T).
```

When $`|F|\le |G|`$, emptiness would give $`|T|+1=|R|\le |F|\le |G|\le |T|`$, a contradiction. For $`|F|>|G|`$, take $`T=G`$ and $`R\subseteq F`$ of size $`|G|+1`$. Every sufficiently late occurrence of this pair gives a missed sum. Lemma 6 handles all sufficiently large sums outside $`W`$.

**Why this does not give the partition.** The complement is contained in $`\bigcup_i [w_i/2,w_i]`$. Even after any fixed finite modification, for all large $`i`$ it has no point strictly between $`w_i`$ and $`w_{i+1}/2`$. Its double sumset therefore misses the entire interval $`(2w_i,w_{i+1}/2)`$. Adding a single element cannot make this complement a basis.

### The balanced exchange in the published constructions

Theorem 2 of the squarefree paper with $`r=1`$ constructs a minimal basis, <https://users.renyi.hu/~p_erdos/1979-02.pdf#page=8>. For a fixed member $`a`$, infinitely many of its designated sums $`w`$ have just $`w-a`$ restored from $`S(w)`$. Delete $`a`$ and add a fixed squarefree outsider $`b`$. At every sufficiently large such $`w`$, the added $`b`$ lies below $`w/2`$. The only available upper summand still needs $`a`$. This balanced exchange leaves a nonbasis.

Theorem 4 with $`s=1`$ constructs a nonbasis maximal relative to $`Q`$, <https://users.renyi.hu/~p_erdos/1979-02.pdf#page=9> and <https://users.renyi.hu/~p_erdos/1979-02.pdf#page=10>. Here a fixed squarefree outsider $`b`$ has its partner $`w-b`$ restored at every sufficiently late designated sum. Adding $`b`$ and deleting one fixed member preserves all these representations for large $`w`$. Lemma 6 gives the remaining coverage despite the deletion. This balanced exchange leaves a basis. Thus both examples illustrate why one must control the additions and deletions together.

## The simultaneous argument and its sources

**Repeated exchanges.** The 1976 paper tests finite pairs repeatedly by prescribing reflected summands at a sequence of special sums, pp. 180–182, <https://users.renyi.hu/~p_erdos/1976-32.pdf#page=10>, <https://users.renyi.hu/~p_erdos/1976-32.pdf#page=11> and <https://users.renyi.hu/~p_erdos/1976-32.pdf#page=12>. Theorem 1 here requires the prescribed partners to be squarefree. Lemma 3 of the squarefree paper provides simultaneous reflections of each old finite set. The sum itself need not be squarefree. For example, reflecting $`1,2,3`$ into $`Q`$ forces the sum to be divisible by four.

**The probability estimate.** Erdős and Nathanson, *Systems of distinct representatives and minimal bases in additive number theory*, Lecture Notes in Mathematics **751** (1979), 89–107, <https://doi.org/10.1007/BFb0062704>, Lemma 1, <https://www.theoryofnumbers.com/melnathanson/pdfs/nath1979-38.pdf#page=4>, gives the bound used in Section 4. In the lemma take the first family to consist of the $`s`$ random groups incident with the retained matching, padding each singleton by a fresh dummy point of opposite color. The second family consists of its $`m`$ edges. Each family is disjoint internally. No two-point group equals an edge, because their sums differ or the group uses a dummy. There are $`2^s`$ equally likely choices of one undesired-color representative from each group. Failure means these representatives meet every edge. The lemma bounds the number of such choices by $`2^s(3/4)^m`$. The proof gives a direct comparison with independent fair coins for this case.

In the same paper Theorems 9–11 use finite reflection and a logarithmic representation bound to obtain a nonbasis maximal relative to the given set of summands, <https://users.renyi.hu/~p_erdos/1979-25.pdf#page=15> and <https://users.renyi.hu/~p_erdos/1979-25.pdf#page=16>. For $`U=\{u_1<u_2<\cdots\}`$ the logarithm there uses the index $`j`$ of $`u_j`$. A fixed coefficient strictly larger than $`1/\log(4/3)`$ suffices for the series in Theorem 2. At equality the comparison gives only a harmonic upper bound.

**Why random coloring alone fails.** Compare Erdős and Nathanson, *Partitions of bases into disjoint unions of bases*, Journal of Number Theory **29** (1988), 1–9, <https://doi.org/10.1016/0022-314X(88)90088-1>, especially <https://users.renyi.hu/~p_erdos/1988-25.pdf#page=2>, <https://users.renyi.hu/~p_erdos/1988-25.pdf#page=3> and <https://users.renyi.hu/~p_erdos/1988-25.pdf#page=5>. Under the summability hypothesis here, simply coloring all points independently makes both colors bases for $`U`$ almost surely, even after any finite deletion. For fixed $`K`$ the probability of missing $`n`$ in one color after deleting $`K`$ is at most $`(3/4)^{r(n)-|K|}`$. Sum over $`U`$ and intersect the probability-one events for both colors and all finite $`K`$. This would preclude even the empty-exchange requirement on $`B`$.

## Checks on the construction

1. **Order of choices.** The bound $`L_i`$ counts reservations through stage $`i`$ and is known before choosing $`b_i`$. The series tail can therefore pay for all those points. The bound on $`e(n)`$ stays valid between $`w_i`$ and $`b_{i+1}`$, since the next reservations begin at or above $`b_{i+1}`$. Convergence forces $`r(n)\to\infty`$ along all of $`U`$, including the possibly sparse set of available reflections.
2. **Conditioning.** The unreserved groups are determined before any test is chosen. Only their coins enter the failure estimate. Conditioning instead on the realized list of tests could reveal earlier coin values. A fixed finite deletion destroys at most one edge per deleted point at a given sum. The countable intersection allows the exchange to be chosen after seeing the colors. The cutoff beyond which all required representations exist may depend on the exchange.
3. **The diagonal and the other color.** At a sum testing $`C`$, a midpoint in $`X`$ is assigned to the other color. Without this rule a double could survive a test designed to omit that sum. The protected pairs have both endpoints new and therefore survive every exchange supported in the old set. One pair would suffice at each stage.
4. **Infinitely many failures.** The two sets of eligible old partners, $`R\setminus P`$ and $`J\setminus T`$, are disjoint. Their total size counts exactly the surviving unordered representations at a late test for $`C`$. At the empty test for $`B`$ with no exchange this number is zero. More generally, each exchange that should leave a nonbasis has a valid test recurring at infinitely many distinct targets.
5. **Necessity in Theorem 2.** The proof of necessity only uses $`r(n)\to\infty`$ along $`U`$ to rule out a finite complement. For any given finite $`H`$, the same deficient exchange leaves every point of $`H`$ outside the modified set. Adding any one of them restores a basis. Finitely many eventual coverage conditions then hold together on arbitrarily large missing targets. This gives a single reflection working for all of $`H`$.

The argument proves existence. It gives no threshold for necessity of the series hypothesis, no effective procedure for choosing a successful infinite sequence of colors and no higher-order result. Nathanson's constructive question for the positive integers concerns a different ambient set, <https://arxiv.org/pdf/2310.18277#page=7>. The reviews are mathematical readings by OpenAI Codex. The proof has no external referee report. The theorems were later [proved in Lean](FORMALIZATION.md).
