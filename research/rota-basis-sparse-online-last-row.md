# An online last-row theorem for sparse reference-basis dependencies

**Two final arrivals.** [David Ganz, Theorem 1.1](https://hexagonmath.org/pdf/2612.10658v1#page=3) allows the last two bases to arrive separately, with each placement irrevocable. The first $`n-2`$ bases must be adapted to a common flag with rank increments two. The ambient matroid must satisfy Ingleton’s inequality, be almost entropic, or have a pseudomodular lattice of flats. These restrictions matter when comparing online placement criteria.

**Status.** Structural partial result on Rota's basis conjecture, allowing an arbitrary last basis after the other rows have been placed. No unrestricted resolution, independent review, formal verification, or priority claim.

## Statement

Let $`M`$ be rank $`n\ge2`$, let $`B`$ be a reference basis labelled by the residues modulo $`n`$, and let $`B_1,\ldots,B_{n-1}`$ be input bases. Label each row via its common elements and fundamental-circuit exchange matching to $`B`$, as in the [reference-distance proof](https://github.com/1337isnot1337/solved-conjectures/pull/2372). A nonreference replacement with label $`x`$ in row $`i`$ is a special cell. Let $`m`$ be the maximum number per row, and $`D`$ the maximum outdegree of the directed graph of dependencies between special cells in distinct rows and labels, putting an arc from one special cell to another if the latter's label is in the former's fundamental circuit.

For each row $`i`$, forbid a nonzero residue $`d`$ if some special cell with label $`x`$ in that row has $`x+d`$ in its fundamental circuit. Let $`U`$ bound both the number of forbidden residues per row and the number of rows forbidding a given residue. Write $`N=n-1`$. If
```math
U\le N/128,\qquad (1024m+4)D\le N,
```
the $`n-1`$ rows can be placed before the last row is known so that every basis of every rank-preserving extension of $`M`$ can serve as the last row. If there are no forbidden residues and no directed dependencies, the conclusion holds with no numerical condition.

## Form of the placement and the matching for an arbitrary last row

Use a cyclic Latin square with virtual last row of shift zero, and pick a permutation of the nonzero residues for the shifts of the known rows. Column $`a`$ now has one cell of each reference label except $`a`$. If the shift avoids the unary forbidden residues, every special element in column $`a`$ has a fundamental circuit avoiding $`a`$, so lies in the hyperplane $`\mathop{\mathrm{cl}}_M(B-a)`$. If the dependency graph of the specials in that column is acyclic, order the specials so earlier labels carry all nontrivial same-column dependencies of each replacement. After contracting the nonreplaced reference labels in the column, this triangular condition makes the replacements an independent set by induction on that order: each new replacement is in the span of the earlier labels and its own label but not in the earlier span. This is exactly the circuit argument for the complete cyclic placement, now in the rank-$`(n-1)`$ hyperplane restriction. Hence every incomplete column is already a basis of $`\mathop{\mathrm{cl}}_M(B-a)`$.

In a rank-preserving extension, the same $`n-1`$ elements still span the same flat as $`B-a`$, because the original restriction preserves dependencies and ranks, and equality of ranks at two spanning sets persists. For any last basis $`L`$, make a bipartite graph from $`L`$ to the labels $`a`$ by joining an element to the missing labels whose hyperplanes it avoids. If an element equals a reference label, it has that label as its neighbor. Otherwise its neighbors are exactly the reference labels in its fundamental circuit in the extension. For any subset $`X\subseteq L`$, each element of $`X`$ is spanned by its neighbors, so $`|X|`$ cannot exceed the number of their union by independence. Hall gives the required matching. Thus the placement is genuinely online against arbitrary rank-preserving extension bases.

## Finding the row shifts

Choose $`\sigma`$ uniformly from the permutations of the $`N`$ available nonzero residues. Unary forbidden events fix the value of one shift. Higher-order events correspond to a directed simple dependency cycle of length $`k\ge2`$ with distinct rows and labels, together with a common target column $`a`$. They fix $`\sigma(i)=a-x`$ for its cells $`(i,x)`$; discard a target if any required value is zero. All events are canonical, and the Lu–Székely conflict-graph theorem applies. Connect any two events sharing a row or a residue, a supergraph of the required negative dependency graph. An event fixing $`k`$ assignments has probability $`1/(N)_k\le(\mathrm e/N)^k`$.

Use the lopsided local lemma with $`u_k=(4/N)^k`$. The total parameter weight for events touching a fixed row or residue from unary constraints is at most $`4U/N`$. For length $`k\ge2`$, the number of cycles through a fixed row is at most $`mD^{k-1}`$, as there are $`m`$ starting cells and $`k-1`$ prescribed directed steps. Thus for events touching a row the number is at most $`n mD^{k-1}`$. For a specified residue, each cycle contributes at most $`k`$ translated events and the sum of the per-row cycle counts is at most $`N mD^{k-1}`$. The same upper bound $`nmD^{k-1}`$ is therefore valid. Since $`n\le 2N`$, the sum at a given row or residue is bounded by
```math
Q\le\frac{4U}{N}+\frac{32mD}{N-4D}\le\frac1{16}.
```
When $`D=0`$, omit the second term. If there are any events at all, the hypotheses imply $`N`$ is large enough that all $`u_k\le1/2`$: a nonzero $`U`$ gives $`N\ge128`$, and $`D>0`$ gives $`N\ge1028`$. Each event of size $`k`$ sees parameter weight at most $`2kQ`$, so its neighboring product is at least $`\exp(-4kQ)\ge\exp(-k/4)`$. Since $`4>\mathrm e^{5/4}`$, the lopsided local lemma avoids every event simultaneously. If there are no events, any permissible shifts suffice.

## Sources and distinction

- [Lu and Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63) supply the canonical-events negative dependency theorem. The contribution here is the reference-column reduction, unary circuit prohibitions and simultaneous cycle avoidance.
- [Ercan, Rota's basis conjecture in dimension and characteristic p](https://arxiv.org/abs/2612.11136) proves distinct marked-entry and universal last-basis results, including prescribed common flags in matroids. No common flag or representability is assumed here, but sparse fundamental-dependency and residue hypotheses are required.
- [Bollen and Draisma, An online version of Rota's basis conjecture](https://arxiv.org/abs/1312.5953) studies unrestricted online input and obstructions. This statement fixes the first $`n-1`$ rows and permits them to be placed jointly; it does not make an unrestricted sequential online claim. The unrestricted conjecture remains open.
