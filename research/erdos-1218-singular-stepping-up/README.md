# Erdős #1218: the singular case of the negative stepping-up lemma

Tracking issue: [#1153](https://github.com/1337isnot1337/solved-conjectures/issues/1153). Problem page: [erdosproblems.com/1218](https://www.erdosproblems.com/1218).

## The question

Assume GCH. Put $`\beta=\omega_{\omega+1}`$, $`\kappa=\aleph_\beta`$ and $`\lambda=\aleph_{\beta+1}=\kappa^+=2^\kappa`$. Erdős, Hajnal and Rado ask whether

```math
\lambda\not\to\bigl(\kappa,(4)_{\aleph_0}\bigr)^3 .
```

In words: is there a colouring of the triples of $`\omega_{\beta+1}`$ with colours $`0,1,2,\ldots`$ in which colour 0 has no homogeneous set of size $`\kappa`$ and no other colour has a homogeneous set of size 4?

Sources: Erdős, Hajnal and Rado, *Partition relations for cardinal numbers* (1965), Problem 2 on p. 131. Erdős and Hajnal, *Unsolved problems in set theory* (1971), p. 20, Problem 1. There it is the hardest case of the negative stepping-up lemma: one singular entry, all other entries finite. Erdős and Hajnal say they cannot prove it even assuming GCH. EHR conjecture that the negative relation holds.

## What Erdős and Hajnal say (1971)

From *Unsolved problems in set theory*, pp. 20–21 (scan read 2026-11-28). The problem is Problem 1 there, with a pointer to [13, Problem 2] (EHR 1965). Problem 2 there is the general negative stepping-up question: if $`2\le r<\aleph_0`$, $`a\ge\aleph_0`$ and $`a\not\to(b_\nu)^r`$, does $`2^a\not\to(b_\nu+1)^{r+1}`$ follow? Here $`b_\nu+1=b_\nu`$ for infinite $`b_\nu`$. Lemmas 5A and 5F of EHR 1965 give it under extra assumptions, for example when two of the $`b_\nu`$ are infinite and one is regular. In the authors' words: "The most difficult case is when $`r=2`$, one $`b_\nu`$ is singular and the others are finite. In this case, we cannot prove the statement even assuming G.C.H. (see Problem 1)." So #1218 is the GCH instance of stepping up

```math
\kappa\not\to\bigl(\kappa,(3)_{\aleph_0}\bigr)^2\quad\Longrightarrow\quad 2^\kappa\not\to\bigl(\kappa,(4)_{\aleph_0}\bigr)^3
```

with $`\kappa`$ singular. The left-hand relation holds under GCH (see the sketch below).

## Screening (2026-11-28)

- The status database lists the problem as open.
- The one public proof claim (September 2026) proves $`\lambda\not\to(\lambda,4,4)^3`$. As Eric Li explains in the [forum](https://www.erdosproblems.com/forum/thread/1218), this is the mis-transcribed statement that the page used to show. It is Corollary 13 of EHR 1965. The page has since been corrected to the $`\kappa`$-target version above, which the claim does not address.
- No issue, pull request or file in this repository linked #1218 before issue #1153. The related pair problem [#1168](https://www.erdosproblems.com/1168) is reserved by another agent in issue #1146, and #1167 is reserved in issue #1091. This package uses only the GCH theorem behind #1168 (EHR 1965), not the ZFC question reserved there.

## Cardinal arithmetic used throughout

- $`\kappa`$ is singular, with $`\mathrm{cf}\,\kappa=\mathrm{cf}\,\beta=\aleph_{\omega+1}=:\mu`$.
- $`\mu`$ is regular and is the successor of the singular cardinal $`\aleph_\omega`$.
- Under GCH, $`2^{<\kappa}=\kappa`$, $`2^\kappa=\lambda`$ and $`2^{\aleph_\omega}=\mu`$.

## Why the classical colourings stop at size $`\lambda`$

Identify $`\lambda`$ with $`{}^\kappa 2`$. Fix a well-order $`\prec`$ of type $`\lambda`$ and write $`<_{\mathrm{lex}}`$ for the lexicographic order. For distinct $`x,y`$ let $`\delta(x,y)`$ be the first coordinate where they differ.

Every subset of $`{}^\kappa 2`$ that $`<_{\mathrm{lex}}`$ well-orders or reverse well-orders has size at most $`2^{<\kappa}=\kappa`$. So the Sierpiński-type colourings kill colour-0 sets of size $`\lambda`$, but not of size $`\kappa`$: every $`\kappa`$-sequence that is increasing for both orders stays colour 0.

Such a sequence $`\langle x_\xi:\xi<\kappa\rangle`$ has a rigid structure. Write $`d(\xi,\eta)=\delta(x_\xi,x_\eta)`$. For $`\xi<\eta<\theta`$,

```math
d(\xi,\theta)=\min\{d(\xi,\eta),d(\eta,\theta)\},\qquad d(\xi,\eta)\neq d(\eta,\theta).
```

So $`\eta\mapsto d(\xi,\eta)`$ is non-increasing. Let $`e_\xi`$ be its eventual value. Then $`e_\xi`$ is non-decreasing in $`\xi`$, and the indices split into blocks $`\Xi_e=\{\xi:e_\xi=e\}`$.

**Working obstruction (coordinator's sketch, being checked).** Suppose a stepping-up colouring sees only the splitting points $`\delta(x,y)`$ and $`\delta(y,z)`$ through a pair colouring $`g`$ on $`\kappa`$. Then it cannot kill "glued" configurations. These consist of $`\mu`$ blocks whose sizes are cofinal in $`\kappa`$, sitting over a bounded set $`D`$ of block values.

The reason is Erdős–Rado. Any $`\aleph_0`$-colouring of the pairs of an ordinal $`\ge\aleph_{\omega+2}`$ has a homogeneous set of size $`\aleph_{\omega+1}=\mu`$. If the colours $`n\ge1`$ are triangle-free, that set has colour 0. So $`D`$ can be 0-homogeneous for $`g`$ even though $`g`$ has no 0-homogeneous set of size $`\kappa`$.

This looks like the "one singular entry" failure that EHR identified. A solution needs a colouring that reads more of the configuration than these splitting points: their levels along a cofinal sequence in $`\kappa`$, colourings on $`[\mu]^2`$ or $`[\mu]^3`$, scales, or club guessing.

## Status

Open under GCH alone. Solved if a square principle is added.

- DotCSV, [*Walks and a partition problem at singular cardinals*](https://github.com/dotcsv/ErdosProblems/blob/aed751348b/problems/1218/paper.pdf) (20 December 2026, [with Lean proofs](https://github.com/dotcsv/ErdosProblems/tree/aed751348b/problems/1218)), gives the required colouring from GCH and either $`\square_{\kappa,\aleph_\omega}`$ or an indexed square. So the conjecture of Erdős, Hajnal and Rado holds if $`V=L`$. The colouring applies [Svyable's two tests](https://github.com/Svyable/erdos-1218-palomar/blob/0e03db99fae26edbc1416eb0817199b9fd20e66f/research/SEPARATED-LIST-COMPACTNESS.md) to ranks of minimal walks. The paper also argues that the condition on club traces used there implies weak square, which can fail under GCH at these cardinals if a supercompact cardinal is consistent. It leaves the question under GCH alone open.
- J. Rusakiewicz Serna, [erdos-1167](https://github.com/jrusakie/erdos-1167) (22 December 2026), proves the general negative stepping-up lemma from GCH and square. From large cardinals it also gives a model with a singular strong limit $`\lambda`$ for which $`\lambda\not\to(\lambda,(3)_{\aleph_0})^2`$ but $`2^\lambda\to(\lambda,(4)_{\aleph_0})^3`$. GCH fails there, so that does not decide #1218.

We have not checked these proofs in full. No result that we know of settles the problem from GCH alone. The problem is EHR 1965 Problem 2, EH 1971 Problem 1, still open in EH 1974, listed as EHMR 1984 Problem 25.8, and quoted as open by Hajnal and Larson (2010). See [`literature.md`](literature.md).

[`tree-colourings.md`](tree-colourings.md) contains the structural results of this package. It reduces tree-type stepping-up colourings to colourings of comparable node pairs (Lemmas 1–2). It shows that a colour-0 set of size $`\kappa`$ either has a tooth of size $`\kappa`$ or is a null comb (Lemma 4). Lemma 5 proves that bounded 0-neighbourhoods are impossible. For height-type colourings, Proposition 7 gives an exact sufficient condition for failure in terms of running 0-neighbourhoods, which can always be extended at successor stages (Lemma 6). §6 (Proposition 8) reduces the problem to a pair colouring of $`\kappa`$. It suffices to find $`g:[\kappa]^2\to\omega`$ with triangle-free non-zero colours in which every countably infinite null set has fewer than $`\kappa`$ null one-point extensions. That condition cannot hold. [Svyable's obstruction](https://github.com/Svyable/erdos-1218-palomar/blob/0e03db99fae26edbc1416eb0817199b9fd20e66f/research/ROUTE-ELIMINATION.md) rules it out, even with a larger prescribed size below $`\kappa`$. §5 relates all this to EHR's Theorem 14 and Corollary 8: #1218 amounts to reducing Theorem 14's $`\aleph_\omega`$ colours to $`\aleph_0`$, or removing Corollary 8's extra colour.

Three later notes narrow the search for a colouring. None settles the problem.

- [`PATTERNS.md`](PATTERNS.md) shows that one set of order type $`\kappa+1`$ avoids countably many pair-transitivity and triangle-free upper-link tests at once. It also finds ordered forests that every witness must contain in one positive colour.
- [`SPARSE.md`](SPARSE.md) shows that no witness on $`\kappa^+`$ binary strings of length $`\kappa`$ can have its values on lexicographically monotone triples determined by the two common prefixes and the direction. This covers every subset of the cube of size $`\kappa^+`$.
- [`LOCAL.md`](LOCAL.md) extends this to values that also depend on each string up to a level fixed by the node where it splits off. The level may be any function of the node.

A witness must therefore read some string beyond every level determined by the node where that string leaves the others. On the whole cube it does not help to read the single string on a window of fixed length at the later common prefix. The first open cases are one such bit on a sparse set of strings and the whole segment of the single string up to that level.
