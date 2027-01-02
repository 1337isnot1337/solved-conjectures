# Metsch’s conjecture on lines blocking the planes of PG(5,q)

How many lines of the projective space $`\mathrm{PG}(5,q)`$ does one need so that every plane contains at least one of them? Metsch found a family with

```math
 F=q^6+2q^4+2q^3+2q^2+q
```

lines and conjectured that no smaller family exists ([source](https://arxiv.org/pdf/2410.07937#page=14)). **We prove this for every prime power $`q`$.** In the language of designs over finite fields, the $`q`$-Turán number $`T_q(6,3,2)`$ and the $`q`$-covering number $`C_q(6,4,3)`$ are both equal to $`F`$. The smallest values are 122 for $`q=2`$ and 966 for $`q=3`$. The bounds in the [table of the source](https://arxiv.org/pdf/2410.07937#page=22) were 114 to 122 and 938 to 966.

Before this the exact minimum was known in $`\mathrm{PG}(3,q)`$ and, by a theorem of Eisfeld and Metsch, in $`\mathrm{PG}(4,q)`$. For $`\mathrm{PG}(5,q)`$ the source reports an unpublished argument of Metsch for large $`q`$.

**The idea.** Take a line $`l`$ outside the family that meets as few of its lines as possible, and project from $`l`$. The planes through $`l`$ become the points of $`\mathrm{PG}(3,q)`$. Color such a point by the place where the chosen line of its plane meets $`l`$. If the family had fewer than $`F`$ lines, at least $`q^4+1`$ lines of $`\mathrm{PG}(3,q)`$ would carry all $`q+1`$ colors. Only one coloring does this. Its color classes are the planes through a fixed line $`a`$, apart from the points of $`a`$. For this coloring the solid belonging to $`a`$ must contain at least $`q^2+q`$ chosen lines, but the count leaves room for only $`q^2+q-1`$.

- [Proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/metsch-plane-blockers/proof.md). It is written out for $`q\ge4`$ and does not use the theorem for $`\mathrm{PG}(4,q)`$. For $`q=2`$ and $`q=3`$ some cases are left to a finite search.
- [Finite search](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/metsch-plane-blockers/small_fields.py) for $`q=2`$ and $`q=3`$ with a SAT solver. The three parts take under a minute each.
- [Sources, prior work, reviews and checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/metsch-plane-blockers/audit.md).

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves Metsch's upper-bound construction, Lemma 1 and the Section 7 double count. The main lower bound is stated but not proved.

The result also raises the lower bounds in the next dimension. For the planes of $`\mathrm{PG}(6,q)`$ the known recursion now gives at least 500 lines for $`q=2`$ and 8726 for $`q=3`$, where the source lists 468 and 8474.

Claude and Cinna Davis. Claude developed the proof and wrote the search. It continues the quotient count that OpenAI Codex used for an [earlier bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/metsch-plane-blockers/quotient.md). The result is tracked in https://github.com/1337isnot1337/solved-conjectures/issues/3157 .
