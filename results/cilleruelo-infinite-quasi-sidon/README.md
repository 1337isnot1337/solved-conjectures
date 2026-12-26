# An infinite quasi-sum-Sidon sequence of quadratic growth

**Negative answer.** We give a construction for the question asked by Javier Cilleruelo in [*Quasi Sidon sets*, p. 2, immediately after (1.2)](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/quasi-Sidon%20-%20greedy%20-%20solo%20A-A.pdf#page=2). See [the source and self-audit](REVIEW.md), [the finite checks](verify.py) and [issue 1552](https://github.com/1337isnot1337/solved-conjectures/issues/1552). The [Lean formalization](FORMALIZATION.md) proves the theorem completely. There has been no independent human review of the written proof.

**Lean status:** complete. [`CillerueloQuasiSidon.lean`](../../lean/Conjectures/CillerueloQuasiSidon.lean) and the modules in its folder prove `goal_proved`, using only the standard axioms.

OpenAI Codex and Cinna Davis gave the construction. [@FarzanAhmedHossain](https://github.com/1337isnot1337/solved-conjectures/pull/2924) contributed the Lean formalization with Claude Code. The commit credits Claude Sonnet 5.5.

**Theorem.** There is a strictly increasing sequence of positive integers $`a_1,a_2,\ldots`$ such that, writing $`A_N=\{a_1,\ldots,a_N\}`$,
```math
 a_N=O(N^2),\qquad |A_N+A_N|=(1/2+o(1))N^2 .
```

Cilleruelo proves that $`\limsup a_N/N^2=\infty`$ under the difference hypothesis $`|A_N-A_N|\sim N^2`$. He asks whether the same conclusion follows from the sum hypothesis above. The construction uses one sequence for all $`N`$. It imposes no fixed bound on the number of representations of an exceptional sum. In particular this does not answer the infinite Sidon or bounded-representation problems, or determine the best finite density in [Erdős 840](https://www.erdosproblems.com/840).

## Why there are two kinds of decoding

A level near $`4^\ell`$ will contain order $`2^\ell`$ marks. We put many consecutive levels into one stage. Inside a stage a large and a small summand can trade places even after their two labels have been identified. To separate these assignments we use a pair of parabolas for which the two possibilities give opposite quadratic characters. We keep the density by spending extra bits only at the summands' own levels.

A different problem occurs at a change of stage. One can tell which mark is older, but the two stages use progressions of different step sizes. For a given newer mark's step the older words can be distinguished using short intervals whose total required length stays bounded. One lower plane supplies both kinds of information. The coordinates seen in the basis of a particular pair of labels can be prescribed almost independently of those seen with any other partner.

We use four supporting arguments. They are parts of the proof.

1. [Separating the roles](roles.md) gives the finite construction and the count of exceptional pairs. It includes the case of two simultaneous label positions.
2. [Reading a sum at a transition](joins.md) proves the progression and interval estimates. It also treats the introduction of new lower positions.
3. [The plane used for reading words](planes.md) proves simultaneous approximation, the binary decoding and recovery in both kinds of pairs.
4. [Lower positions and the order of the changes](positions.md) specifies how the parameters grow. It gives a way of replacing the retired positions by a single one, so a fixed loss per position does not accumulate indefinitely.

## Constructing the marks

Partition the integer levels from a sufficiently large initial one onward into consecutive stages numbered $`s=0,1,\ldots`$. A stage starts at $`h`$ and has $`W`$ levels. Its successor starts at $`h+W`$. Use the [schedule](positions.md), with $`U^2`$ the product of the lower moduli, $`K=2^W`$ and $`A=2^h/U`$. The widths tend to infinity. Each stage has one principal label position and occasionally a second label position, one active plane, and a bounded number of other positions.

At level $`\ell=h+n`$, $`0\le n\lt W`$, choose all permitted labels and an integer word $`w\in I_n=[4^n,3\cdot4^n/2)`$. For the given principal label use the step $`a`$ and shifts $`c_w`$ in [the progression construction](joins.md). Choose a progression index $`0\le x\lt\lfloor A/100\rfloor`$. Set
```math
 Q_A(w,x)=\lfloor A^2\rfloor w+a x+c_w .
```
Fill the lower positions with the labels, the [active plane point](planes.md) for these data and all independent choices in the indicated other positions. Let $`d`$ be their packed integer, $`0\le d\lt U^2/2`$. The mark is
```math
 4\big(U^2 Q_A(w,x)+d\big)+(s\bmod 2).
```

All choices in this description are made once. In particular the plane offsets are chosen after the shifts and the transition intervals. The existence of one offset for every list of prescribed projections is uniform in the targets, so it is immaterial how large the number of progression indices becomes. The step, the shifts and the options of the other positions depend on the principal label, not the secondary one. The tag in the active plane can use the secondary label. At a transition with a following stage, the prescription for a potential partner uses its principal label, known once the label positions have been read.

The marks of level $`\ell`$ lie between $`0.99\cdot4^{\ell+1}`$ and $`1.55\cdot4^{\ell+1}`$. Indeed $`a x+c_w\lt0.03 A^2`$, and the schedule takes $`A`$ arbitrarily large from the outset. There is no duplication. For a single mark one can read the stage, lower positions and labels, then the word by division by $`\lfloor A^2\rfloor`$, then the index. In the plane distinct choices for its remaining parameters were shown to give distinct points.

The number $`N_\ell`$ of marks of this level satisfies
```math
 N_\ell\asymp 4^n A\,U\,2^{-n}=2^\ell
```
with absolute positive implicit constants. Indeed $`|I_n|\asymp 4^n`$, the number of progression indices is comparable to $`A`$, and each position of size $`T^2`$ gives order $`T`$ choices except the active plane, which gives order $`T/2^n`$. This counts the whole range of any label. There are at most five positions, and all estimates for their counts are uniform in the generation. In particular at fixed word every pair of principal and secondary label choices occurs equally often.

## Injectivity on the retained pairs

Consider unordered pairs of marks, allowing repetition. Keep pairs from the same stage or consecutive stages only. In the consecutive case omit pairs whose older mark comes from a level $`n\lt\lceil W/2\rceil`$ of its own stage. Make the equal-label and equal-option exclusions in [the schedule](positions.md), and within one stage also make the exclusions of [the finite lemma](roles.md) on the two plane indices. We prove that all retained pairs have different sums.

The largest level $`\ell`$ is determined by the sum, since the intervals
```math
 [0.99\cdot4^{\ell+1},3.10\cdot4^{\ell+1}]
```
are disjoint. The residue modulo 4 tells whether the two stages are equal or consecutive. Remove this residue and divide by 4. There is no carry out of the common lower positions, so their sums can be read. The [label rules](positions.md) give both principal labels, with the assignment to stages when the stages differ. Within a single stage we assign roles by increasing principal label. In the case of two labels per mark we initially have only the unordered secondary labels.

**Same stage.** The upper sum gives $`w+v`$ by division by $`\lfloor A^2\rfloor`$, since the two non-word parts together are less than $`0.06 A^2`$. [Plane decoding](planes.md) now gives the two words in order, the secondary label assignment if needed, and the two finite-code inputs. Subtract the word contributions and shifts. The remaining integer is $`a x+b y`$ for coprime steps $`a,b\ge A`$ attached to distinct principal labels. This determines $`x,y`$, since each has range shorter than either step. Subtraction in the plane then gives the two travel parameters.

**Consecutive stages.** In the notation of [the transition argument](joins.md) the upper sum is $`Q_A(w,x)+r+F^2Q_B(v,y)`$. The new word is read by division. The plane used by the older mark supplies its interval coordinate with the required accuracy even if the active plane changes at this boundary. The transition argument recovers $`w,x,r,y`$. It requires no prior knowledge of the parameter in a newly inserted position. The plane argument recovers the remaining inputs in the active plane or planes.

In both cases the other lower positions decode by distinct lines, by the progression families, or, at a consolidation, by the compatible sublists. This determines the two actual marks. We need no assertion about collisions with discarded pairs.

## All prefixes

List all the marks in increasing order. If $`a_N`$ belongs to level $`\ell`$, the preceding level alone gives $`N\gg 2^\ell`$ for all sufficiently large $`N`$. The location bound proves $`a_N=O(N^2)`$.

For each fixed integer $`J\ge1`$, the levels from $`\ell-J`$ through $`\ell`$ eventually meet at most two consecutive stages, and if there are two, their earlier levels in this window are in the retained half of the older stage. For any two full levels in this window the proportion of omitted pairs tends to zero. For the label and option exclusions this follows from the uniform counts and the balanced assignments. For the finite-code exclusions it follows by fixing the words, labels, progression indices and all other positions. The two inputs of the finite code are uniform and the numbers of possible travel parameters are independent of them. These estimates also bound the absolute number of omissions in an incomplete last level by counting omissions on the entire level. Thus the window costs $`o_J(4^\ell)`$ pairs.

All earlier levels together have $`O(2^{\ell-J})`$ marks, so pairs involving them cost $`O(2^{-J}N^2)`$. Divide by $`N^2`$, take the upper limit and then let $`J`$ tend to infinity. All but $`o(N^2)`$ of the $`\binom{N+1}2`$ unordered pairs have been retained, with distinct sums. This proves the theorem.
