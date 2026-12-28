# Which distance-restricted de Bruijn graphs are word-representable

## Statements

Let $`n\ge1`$ and $`k\ge1`$. The simplified de Bruijn graph $`S(n,k)`$ has as vertices the words of length $`n`$ over $`\{0,\dots,k-1\}`$. Two distinct words are adjacent when one of them is a *shift* of the other, where the shifts of $`x_1x_2\cdots x_n`$ are the words $`x_2\cdots x_nc`$. For $`m\ge0`$, $`S_m(n,k)`$ is the subgraph induced by the words with $`|x_i-x_{i+1}|\ge m`$ for all $`i`$, so $`S_0(n,k)=S(n,k)`$.

Huang, Kitaev and Pyatkin proved for $`m\ge1`$ that $`S_m(2,k)`$ is word-representable if and only if $`k\le3m`$. They also proved that $`S_m(n,k)`$ is word-representable if $`k\le4m`$ for $`n=3`$, if $`k\le5m`$ for $`n=4`$, and if $`k\le2mn`$ for $`n\ge5`$. They left open whether "if" can be replaced by "if and only if" in the last three statements ([arXiv:2312.10377v1](https://arxiv.org/abs/2312.10377v1), Section 5). The answer is yes for $`n=3`$ and no for every $`n\ge4`$.

**Theorem 1.** For all $`n\ge4`$ and $`k\ge1`$ the graph $`S(n,k)`$ is word-representable. Hence $`S_m(n,k)`$ is word-representable for all $`n\ge4`$, $`m\ge0`$ and $`k\ge1`$.

**Theorem 2.** For $`m\ge1`$ the graph $`S_m(3,k)`$ is word-representable if and only if $`k\le4m`$.

Theorem 1 is proved by hand. Theorem 2 uses a computer-checked refutation of one finite system.

For $`m=0`$, Petyuk proved that $`S(n,2)`$ is always word-representable and that $`S(2,k)`$ and $`S(3,k)`$ are not for $`k\ge3`$ ([arXiv:2210.14762v2](https://arxiv.org/abs/2210.14762v2)). With Theorem 1 this gives the full list: $`S(n,k)`$ is word-representable if and only if $`k\le2`$ or $`n\notin\{2,3\}`$. For $`n=1`$ the graph is complete.

**Earlier work on Petyuk's conjecture.** Petyuk conjectured that $`S(n,k)`$ is not word-representable for all $`n\ge4`$ and $`k\ge3`$. This was already refuted before the present proof. A 3-colouring of $`S(4,3)`$, which makes it word-representable, was published on 27 November 2026 in [open-math-results](https://github.com/kolinhuang0427/open-math-results/blob/main/targets/petyuk-2210.14762-conj1/COUNTEREXAMPLE.md) and then in Lean in [open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2210.14762.lean). The first record credits Knisley, Nigussie and Pór ([JCMCC 73, 2010](https://dc.etsu.edu/etsu-works/16830)) with the 3-colourability of $`S(n,3)`$ for all $`n\ge4`$ under another name. We have seen only the abstract of that paper. Theorem 1 shows that the conjecture fails for every pair it covers, including the pairs with $`k\ge4`$, which the first record lists as open. The graph $`S(4,4)`$ is not 3-colourable, so 3-colourability cannot settle them all.

## Semi-transitive orientations

An orientation is semi-transitive if it has no directed cycle and, whenever $`v_0\to v_1\to\cdots\to v_\ell`$ is a directed path and $`v_0\to v_\ell`$ is an arc, all $`v_a\to v_b`$ with $`a\lt b`$ are arcs. A graph is word-representable if and only if it has a semi-transitive orientation (Halldórsson, Kitaev and Pyatkin). For $`\ell\le2`$ the second condition is automatic. So it suffices to find an acyclic orientation in which *no directed path with at least three arcs joins two adjacent vertices*.

## The orientation

For a sequence of letters write D at position $`i`$ if $`x_i\ge x_{i+1}`$ and A if $`x_i\lt x_{i+1}`$. A word of length at least four has a *type*, the pattern of its first four letters. Split the eight types into

```math
P=\{DDD,\;DAA,\;DAD,\;AAD\},\qquad N=\{AAA,\;ADD,\;ADA,\;DDA\}.
```

Exchanging A and D exchanges $`P`$ and $`N`$. We also write $`w\in P`$ or $`w\in N`$ for a word $`w`$ according to its type.

**Orientation.** Let $`v`$ be a shift of $`u`$, $`v\ne u`$. Direct the edge from $`u`$ to $`v`$ if $`u\in P`$, and from $`v`$ to $`u`$ if $`u\in N`$.

This is well defined. If $`u`$ and $`v`$ are distinct and each is a shift of the other, then $`u=abab\cdots`$ and $`v=baba\cdots`$ with $`a\ne b`$, say $`a\lt b`$. Then $`u`$ has type ADA in $`N`$ and $`v`$ has type DAD in $`P`$, and both rules direct the edge from $`v`$ to $`u`$.

Call an arc $`s\to t`$ *forward* if $`t`$ is a shift of $`s`$ and $`s\in P`$, and *backward* if $`s`$ is a shift of $`t`$ and $`t\in N`$. Every arc is forward or backward.

## Runs

For a sequence $`z_1z_2\cdots`$ the *window* at $`t`$ is $`z_tz_{t+1}z_{t+2}z_{t+3}`$.

**Lemma 1.** Let $`r\ge2`$ and suppose the windows at $`1,\dots,r`$ all have type in $`P`$. Then either $`z_1\ge z_2\ge\cdots\ge z_{r+3}`$, or $`r=2`$ and $`z_1\cdots z_5`$ has pattern DAAD. If they all have type in $`N`$, then either $`z_1\lt z_2\lt\cdots\lt z_{r+3}`$, or $`r=2`$ and the pattern is ADDA.

*Proof.* The type after DDD is DDD or DDA, after DAA it is AAA or AAD, after DAD it is ADA or ADD, and after AAD it is ADA or ADD. Only DDD after DDD and AAD after DAA are in $`P`$. The second claim follows by exchanging A and D. ∎

In particular, a run of at least two windows in $`P`$ starts with DDD or DAA, and a run of at least two windows in $`N`$ starts with AAA or ADD.

**Lemma 2.** If all windows of a periodic sequence have type in $`P`$, the sequence is constant. No periodic sequence has all windows of type in $`N`$.

*Proof.* By Lemma 1 the sequence is nonincreasing, respectively strictly increasing. ∎

## No directed cycles

A backward arc ends in a word in $`N`$ and a forward arc starts in a word in $`P`$. So a backward arc is never followed by a forward arc. A directed cycle therefore has only forward arcs or only backward arcs. If all arcs are forward, its words are the successive length-$`n`$ windows of a periodic sequence, and every word is in $`P`$. By Lemma 2 the sequence is constant, but then consecutive words are equal. If all arcs are backward, the cycle read in reverse gives a periodic sequence with all windows of type in $`N`$, contrary to Lemma 2. So the orientation is acyclic.

## No long path between adjacent vertices

Let $`w_0\to w_1\to\cdots\to w_{i+j}`$ be a directed path with $`i+j\ge3`$. As above, it consists of $`i\ge0`$ forward arcs followed by $`j\ge0`$ backward arcs. Put $`u=w_0`$ and $`v=w_{i+j}`$, and suppose $`u`$ and $`v`$ are adjacent. By acyclicity the arc is $`u\to v`$. We derive a contradiction.

There is a sequence $`x_1\cdots x_{n+i}`$ whose length-$`n`$ windows at $`1,\dots,i+1`$ are $`w_0,\dots,w_i`$, and a sequence $`y_1\cdots y_{n+j}`$ whose length-$`n`$ windows at $`j+1,j,\dots,1`$ are $`w_i,w_{i+1},\dots,w_{i+j}`$. Thus $`u=x_1\cdots x_n`$, $`v=y_1\cdots y_n`$ and

```math
y_{j+r}=x_{i+r}\qquad(1\le r\le n).\tag{1}
```

The windows of $`x`$ at $`1,\dots,i`$ have type in $`P`$, and the windows of $`y`$ at $`1,\dots,j`$ have type in $`N`$. Note that $`n-1\ge3`$.

### The arc from u to v is forward

Here $`u\in P`$ and

```math
y_r=x_{r+1}\qquad(1\le r\le n-1).\tag{2}
```

**Case $`i\ge3`$, $`j=0`$.** By Lemma 1, $`x_1\ge\cdots\ge x_{i+3}`$. By (1) and (2), $`x_{i+r}=x_{r+1}`$ for $`1\le r\le n-1`$. For $`r=1`$ this gives $`x_2=\cdots=x_{i+1}`$. The sequence $`x_2\cdots x_{n+i-1}`$ has period $`i-1`$, so it is constant. It contains $`x_2\cdots x_{n+2}`$, so $`w_1=w_2`$, a contradiction.

**Case $`i\ge2`$, $`j\ge1`$, and $`x_1\ge\cdots\ge x_{i+3}`$.** By (2) the type of $`v`$ starts with DD, and $`v\in N`$, so it is DDA and $`y_3\lt y_4`$. By Lemma 1 no run of two windows in $`N`$ starts with DDA, so $`j=1`$. By (1), $`y_3=x_{i+2}`$ and $`y_4=x_{i+3}`$. So $`x_{i+2}\lt x_{i+3}`$, a contradiction.

**Case $`i=2`$, $`j\ge1`$, and $`x_1\cdots x_5`$ has pattern DAAD.** By (2) the type of $`v`$ starts with AA, and $`v\in N`$, so it is AAA. By Lemma 1, $`y_1\lt\cdots\lt y_{j+3}`$. By (1) and (2), $`y_{j+1}=x_3=y_2`$, so $`j=1`$. By (1), $`y_3=x_4`$ and $`y_4=x_5`$. So $`x_4\lt x_5`$, a contradiction.

By Lemma 1 these cases cover all $`i\ge2`$.

**Case $`i=1`$, $`j\ge2`$.** By (1) and (2), $`y_{j+r}=x_{r+1}=y_r`$ for $`1\le r\le n-1`$. So $`y_1\cdots y_{j+n-1}`$ has period $`j`$. It has at least $`j+3`$ terms, so it contains the windows at $`1,\dots,j`$, which are all the windows of its periodic extension. They have type in $`N`$, contrary to Lemma 2.

**Case $`i=0`$, $`j\ge3`$.** By Lemma 1, $`y_1\lt\cdots\lt y_{j+3}`$. By (1) and (2), $`y_{j+2}=x_2=y_1`$, a contradiction.

### The arc from u to v is backward

Here $`v\in N`$ and

```math
x_r=y_{r+1}\qquad(1\le r\le n-1).\tag{3}
```

**Case $`j\ge3`$.** By Lemma 1, $`y_1\lt\cdots\lt y_{j+3}`$. If $`i=0`$, then $`y_{j+1}=x_1=y_2`$ by (1) and (3), which is impossible. If $`i\ge1`$, then $`u\in P`$ and by (3) its type starts with AA, so it is AAD. By Lemma 1 no run of two windows in $`P`$ starts with AAD, so $`i=1`$. Then $`y_{j+1}=x_2=y_3`$ by (1) and (3), so $`j=2`$, a contradiction.

**Case $`j=2`$, $`i\ge1`$.** By Lemma 1, $`y_1\cdots y_5`$ has pattern AAAA or ADDA. In both cases $`y_4\lt y_5`$. By (3) the type of $`u`$ starts with AA or DD, and $`u\in P`$. If it starts with AA, it is AAD and $`i=1`$ as before. Then $`y_4=x_3`$ and $`y_5=x_4`$ by (1), so $`x_3\lt x_4`$, contrary to type AAD. If it starts with DD, it is DDD, and $`x_1\ge\cdots\ge x_{i+3}`$ by Lemma 1 (directly from the type if $`i=1`$). By (1), $`y_4=x_{i+2}`$ and $`y_5=x_{i+3}`$, so $`x_{i+2}\lt x_{i+3}`$, a contradiction.

**Case $`j=1`$, $`i\ge2`$.** By (1) and (3), $`x_{i+r}=y_{r+1}=x_r`$ for $`1\le r\le n-1`$. So $`x_1\cdots x_{i+n-1}`$ has period $`i`$ and contains the windows at $`1,\dots,i`$, which are all the windows of its periodic extension. They have type in $`P`$, so the sequence is constant by Lemma 2. It contains $`x_1\cdots x_{n+1}`$, so $`w_0=w_1`$, a contradiction.

**Case $`j=0`$, $`i\ge3`$.** By Lemma 1, $`x_1\ge\cdots\ge x_{i+3}`$. By (1) and (3), $`x_r=y_{r+1}=x_{i+r+1}`$ for $`1\le r\le n-1`$. For $`r=1`$ this gives $`x_1=\cdots=x_{i+2}`$. The sequence $`x_1\cdots x_{i+n}`$ has period $`i+1`$, so it is constant and $`w_0=w_1`$, a contradiction.

All cases with $`i+j\ge3`$ are covered, so the orientation is semi-transitive. So $`S(n,k)`$ is word-representable. The graph $`S_m(n,k)`$ is an induced subgraph of $`S(n,k)`$, and word-representability passes to induced subgraphs. This proves Theorem 1. ∎

## Proof of Theorem 2

Let $`m\ge1`$. Huang, Kitaev and Pyatkin proved that $`S_m(3,k)`$ is word-representable for $`k\le4m`$. Let $`k\ge4m+1`$. The words of $`S_m(3,k)`$ over the letters $`0,m,2m,3m,4m`$ induce a copy of $`S_1(3,5)`$, because two of these letters differ by at least $`m`$ exactly when they are distinct. So Theorem 2 follows from the next proposition.

**Proposition 3** (computer-checked). $`S_1(3,5)`$ has no semi-transitive orientation.

The graph has 80 vertices, 310 edges, 20 triangles, 780 four-cycles and no $`K_4`$. A semi-transitive orientation satisfies these conditions.

1. No triangle is a directed cycle.
2. No four-cycle has three edges in the same rotational direction. Otherwise the fourth edge closes a directed cycle, or it joins the ends of a directed path with three arcs. In the second case the four vertices would form a $`K_4`$.
3. The vertex $`012`$ may be assumed to be a source, since any chosen vertex of a word-representable graph is a source in some semi-transitive orientation ([Kitaev and Sun](https://arxiv.org/abs/2110.05405), quoted as Lemma 10 of [arXiv:2312.10377v1](https://arxiv.org/abs/2312.10377v1)).

With one Boolean variable per edge these conditions give 6,288 clauses. They are unsatisfiable. See [Verification](#verification). ∎

## Remarks

- The orientation depends on three comparisons only, so the same proof works over any totally ordered alphabet.
- An exact computation shows that $`S(4,k)`$ is not 3-colourable for $`k=4,5,6`$. It also gives 3-colourings of $`S(4,3)`$, $`S(5,3)`$, $`S(5,4)`$ and $`S(5,5)`$.
- Word length four is needed. Petyuk's theorem on $`S(3,k)`$ shows that no orientation works for $`n=3`$ and $`k\ge3`$.

## Verification

[verify.py](verify.py) uses only the Python standard library.

- `python3 verify.py` builds the orientation of Theorem 1 on 16 graphs, up to $`S(4,6)`$, $`S(5,4)`$, $`S(7,3)`$ and $`S(8,2)`$. It checks that the orientation is acyclic and that no directed path with three or more arcs joins adjacent vertices. This is a check of the statement on small cases, not part of the proof.
- `python3 verify.py cnf s135.cnf` writes the system for Proposition 3. Its SHA-256 is `4fb6c781199cd1ce76981d0fa5608d6729ecd3f07e37c0637ea05c94d42fe977`.
- [rup.cpp](rup.cpp) checks a clausal refutation by unit propagation. Glucose 4, called through python-sat 1.9, produced a refutation, and the checker accepted it after 63,970 steps. It rejects a truncated refutation and a false step. CaDiCaL 1.5.3 also reports the system unsatisfiable.
- `python3 verify.py cnf2 second.cnf` writes a second encoding, built from words instead of the graph and without assuming a source. CaDiCaL 1.5.3 reports it unsatisfiable too. This run has no checked refutation, but it indicates that Proposition 3 does not depend on condition 3.

The proof was [formalized in Lean](FORMALIZATION.md) later. It has not been refereed.
