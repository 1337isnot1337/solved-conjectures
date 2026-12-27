# What a bound on successor joins buys in Kleene’s PA

Partial result for <https://github.com/1337isnot1337/solved-conjectures/issues/2492>. I use [Kleene’s postulates 1–21](https://www.cs.cornell.edu/courses/cs5860/2014fa/documents/Kleene-Introduction%20to%20Meta%20Mathematics-pg%2082.pdf) and the [earlier proof transformation](https://github.com/1337isnot1337/solved-conjectures/blob/0babaa0d27c93d90374780451a51c7bb4030d44c/research/kreisel-kleene-pa/labelled-successors.md). As there, $`\bar n=S^n0`$.

I give a sufficient condition for Kreisel’s conclusion which allows arbitrarily many lines. For a fixed formula and fixed product bound $`H`$, the set of positive integers whose instances have proofs within that bound is periodic from $`4H^2`$ onward, with period dividing $`\mathop{\mathrm{lcm}}(1,\ldots,H)`$. The progressions on this tail have PA proofs. One may impose any additional fixed line cap.

Two examples show what the product measures. For numeral squaring and for finite consistency the least product among all proofs has order $`n`$ in the end numeral $`\bar n`$. Even with just $`O(\log n)`$ lines, squaring costs at most $`O(n(1+\log n)^2)`$.

## The product

A run is a maximal string of successive $`S`$ symbols in a term. When substituting $`t`$ for $`x`$ in a formula, a run of length $`a`$ directly above a replaced occurrence of $`x`$ joins the leading run of $`t`$ of length $`b`$. Record the unordered pair $`\{a,b\}`$ if both are positive, allowing $`a=b`$. Record these joins in postulates 10, 11 and 13, using $`b=1`$ for the successor instance in 13. Fix the justifications and substitutions as part of a proof.

For a conclusion $`A(\bar n)`$ with $`x`$ the only possible free variable of $`A(x)`$, take $`h`$ to be the maximum of 1 and all run lengths in $`A(x)`$. Write $`e`$ for the maximum length directly above a free occurrence of $`x`$, or 0 when there is no positive one. Include also the pairs

```math
\{j,1\}\quad(1\le j\lt h),\qquad
\{n+j,1\}\quad(0\le j\lt e).
```

For a conclusion $`\bar m\cdot \bar m=\bar n`$ we instead include no extra pairs and distinguish both $`m,n`$. Here $`m,n\ge1`$.

Remove duplicates. Assign each remaining pair to one of its summands $`b`$ and let $`c_b`$ be the number assigned to $`b`$. Define

```math
J=\min\prod_b (1+c_b)
```

over these assignments. An empty product is 1. For example, the $`r`$ pairs $`\{j,1\}`$ for $`1\le j\le r`$ cost $`r+1`$. The $`r`$ doublings $`\{2^i,2^i\}`$ for $`0\le i\lt r`$ cost $`2^r`$. Both lists can build the integer given by their cost from 1.

## A cone of proofs

Let $`D`$ consist of 1, the distinguished length $`n`$ (also $`m`$ for squaring), and all $`a,b,a+b`$ from the pairs. Consider the real cone

```math
y_d\ge0,\qquad y_{a+b}=y_a+y_b.
```

The original lengths give a point $`y_d=d`$ with $`y_1=1`$. Any integer point with $`y_1=1`$ gives a literal proof with exactly the same number of lines. Replace each maximal run of length $`d\in D`$ by one of length $`y_d`$, including in the chosen substitutions. Leave other lengths fixed. Length 0 means deletion. A maximal run has no successor immediately above or below it, so deletion creates no new adjacent strings of successors. The join equations preserve each substitution. If a summand was zero to start with, the condition is automatic. The extra equations fix the template $`A`$ and make the new conclusion $`A(\overline{y_n})`$. For squaring the new conclusion has the two lengths $`y_m,y_n`$.

Whenever the new distinguished lengths are positive the new product is at most $`J`$. Transfer an optimal assignment by $`b\mapsto y_b`$, dropping pairs with a zero entry and keeping just one assignment when pairs coincide. If two groups of sizes $`u,v`$ merge, their new factor is at most $`1+u+v\le(1+u)(1+v)`$.

If $`w`$ is any integer point of the cone with $`w_1=0`$, all points $`y+zw`$ work for natural $`z`$. In the one-variable case PA proves

```math
\forall z\, A(\overline{y_n}+\overline{w_n}\cdot z).
```

As in the earlier transformation, work in any model of PA with a fresh parameter $`z`$. A run on $`u`$ becomes $`S^{y_d}(u^*)+\overline{w_d}\cdot z`$ when $`w_d>0`$, and just $`S^{y_d}(u^*)`$ otherwise. This works also for $`y_d=0`$. The two sets of join equations imply agreement of values across substitutions. Postulates 14–21 stay fixed, induction applies to the translated formula with a parameter, and variable restrictions are preserved. Completeness gives the assertion.

### Small generators

Every extreme ray has a nonnegative integer generator with all coordinates at most $`J`$.

To see this, orient each row according to an optimal assignment, so its assigned summand is $`b`$. With $`E_d`$ the corresponding unit vector, the row is

```math
(E_{a+b}-E_a)-E_b.
```

Every square minor has absolute value at most $`J`$. Expand by rows using this split. For each $`b`$ at most one row assigned to it can contribute the separate $`-E_b`$, since two would repeat a row. This gives at most $`J`$ choices. Each remaining determinant is 0 or $`\pm1`$. Expand along any row with at most one nonzero entry, or use the all-ones vector in the kernel when all rows have two entries. The argument includes the case $`a=b`$.

On the positive support of a ray the restricted matrix has nullity one, since otherwise one could perturb in both directions on that support. The signed maximal minors of a set of independent rows therefore give the desired generator after choosing its sign and adjoining zeros. The empty minor is 1.

Every point is a sum of nonnegative multiples of at most $`|D|`$ such generators. For example intersect the cone with the hyperplane where the coordinates sum to one and use the vertices of this compact polytope and Carathéodory’s theorem in the hyperplane.

### Consequences of the generator bound

If there is no ray with $`w_1=0`$ and $`w_n>0`$, then $`n\le J`$. Indeed, in a decomposition of the original lengths the coefficients on generators with first coordinate positive sum to at most 1. Only those generators can contribute to $`n`$ in this case. Otherwise a ray gives a progression through $`n`$ of step at most $`J`$.

More precisely, fix a cap $`J\le H`$, where $`H`$ is a positive integer. In the decomposition subtract the integer parts of the coefficients on generators with $`w_1=0`$, multiplied by their generators. This leaves a nonnegative integral point $`y`$ with $`y_1=1`$. All remaining coefficients are at most 1. The original $`n`$ belongs to a set

```math
a+\sum_{i=1}^s \mathbb N p_i,\qquad
0\le a=y_n\le |D|H\le 3H^2,\qquad 1\le p_i\le H,
```

where $`\mathbb N`$ includes zero. Use all the generators in the decomposition having first coordinate zero and positive $`n`$ coordinate, and let those positive coordinates be the $`p_i`$. Terms with both coordinates zero can be dropped. The dimension estimate uses at most $`H-1`$ distinct pairs by expansion of the product, and at most two distinguished entries besides 1. Every positive element of this set again has a proof within the product and line caps.

For a one-variable conclusion with $`n\ge4H^2`$ the list is nonempty. Put $`p=p_1`$. In the residue graph modulo $`p`$, with directed edges adding any $`p_i`$, there is a path from 0 to the residue of $`n-a`$. A simple one takes at most $`p-1`$ edges. Hence $`n`$ lies on a progression of step $`p`$ starting at a number at most $`3H^2+(p-1)H\lt4H^2`$. Use the corresponding path to add generators to $`y`$ and vary the generator for $`p`$. The entire progression has a PA proof and its positive members have literal proofs within the caps.

Let $`L=\mathop{\mathrm{lcm}}(1,\ldots,H)`$. Any two numbers at least $`4H^2`$ that are congruent modulo $`L`$ therefore have the same membership in the set of instances provable within the caps. For every occupied residue PA proves the whole corresponding tail by the displayed progression argument and division with remainder. In particular, if every instance has a proof with product at most $`H`$, PA proves $`\forall x\,A(x)`$ using these finitely many progressions and the individual proofs below $`4H^2`$, including the instance at zero. There is no appeal to a reflection principle for PA.

## Matching the order of the lower bound

**Lower bounds.** For finite consistency take $`A(x)`$ to assert that there is no PA proof of contradiction with code at most $`x`$, with a usual proof predicate for Gödel’s second incompleteness theorem. Assuming consistency, each standard instance is provable. A PA proof of any positive-step progression would prove consistency by downward closure and cofinality, so every proof has $`J\ge n`$.

For $`\bar m\cdot\bar m=\bar n`$, $`n=m^2`$, a direction with $`w_n>0`$ and $`w_1=0`$ would give

```math
(m+z w_m)^2=n+z w_n
```

for all standard $`z\ge0`$ by the literal transformation and soundness. This is impossible by comparing coefficients, so again $`J\ge n`$.

**Upper bounds using arbitrary numbers of lines.** Use the sublanguage with $`0,1,+,\cdot`$, where $`1`$ abbreviates $`S0`$. We can write finite consistency in this language. There is a fixed $`r`$ such that every theorem of PA in this sublanguage has a proof with all runs of length at most $`r`$. Here is a justification of the uniformity.

Use the arithmetic postulates with each successor replaced by $`t+1`$, together with the equality laws for the two binary functions, and use induction with step $`t\mapsto t+1`$. This presents the same theory on the sublanguage. In one direction PA proves $`Sx=x+1`$. In the other, interpreting $`Sx`$ as $`x+1`$ recovers all PA postulates, including induction by translating its formulas, and $`0+1=1`$ follows from the usual arithmetic laws. One can include $`0+1=1`$ explicitly in the finite list. Use equality as an ordinary predicate with reflexivity, symmetry, transitivity and the function laws, so only ordinary predicate logic is needed.

The finite list has fixed PA proofs. Logical reasoning within the sublanguage uses no runs longer than one. For induction on an arbitrary sublanguage formula $`B(x)`$, first derive

```math
u=v\ \longrightarrow\ (B(u)\leftrightarrow B(v))
```

for fresh variables by ordinary equality reasoning *within the sublanguage*. This can take arbitrarily many lines. Instantiate at $`Sx,x+1`$ and use $`Sx=x+1`$ to convert the step to that of postulate 13. No occurrence of a variable in $`B`$ lies under a run touching that variable. This conversion uses fixed logical inferences on formulas and adds only bounded runs. Together these derivations give the asserted constant $`r`$.

Let $`t_1=1`$ and $`t_{j+1}=t_j+1`$. Suppose $`A(x)`$ belongs to the sublanguage and PA proves $`A(\bar n)`$. First prove $`A(t_n)`$ by the preceding paragraph. This is a PA theorem since the two numeral expressions are provably equal for each fixed $`n`$. Then prove $`t_n=\bar n`$ one addition at a time using the following fixed theorem, with the variables instantiated by $`t_j,\bar j`$.

```math
u=v\ \longrightarrow\ u+1=Sv.
```

To apply it one can take its universal closure and instantiate with closed terms. The only growing pairs are $`\{1,j\}`$, $`1\le j\lt n`$. Finally use the fixed equality theorem for $`A`$ with bare variable positions to obtain the desired conclusion. Assign all these growing pairs to 1. All other pairs lie in a fixed finite set, so the product is $`O(n)`$. For squaring use the same argument with the sublanguage sentence $`t_m\cdot t_m=t_n`$ and convert both terms, using fixed congruence laws. This proves both order estimates.

**Squaring in logarithmically many lines.** A proof of $`\bar a+\bar b=\overline{a+b}`$ for positive $`a,b`$ can be made with a constant number of lines, adding just the pair $`\{a,b\}`$, the pair $`\{1,a\}`$ and pairs in a fixed finite set. Indeed prove

```math
\forall x\, (S^a x=\bar a+x)
```

by postulate 13. The base uses addition by zero and symmetry. At the step use successor congruence on the preceding equality, then addition recursion and transitivity. The term $`S^a(Sx)`$ is literally $`S(S^a x)`$. The induction substitution and successor congruence each record $`\{1,a\}`$. Use the universal forms of symmetry, transitivity and addition recursion with the large terms at bare variable positions. Instantiating the result at $`\bar b`$ records $`\{a,b\}`$. These details matter because congruence in arbitrary term contexts has no assumed bounded cost here.

Read the binary digits of $`m`$ after its leading one. For each current prefix $`d`$ maintain a proof of $`\bar m\cdot\bar d=\overline{md}`$. Start with multiplication by 1. Double $`d`$ and, when the next bit is one, add 1. Each update $`d'=a+b`$ uses the addition proofs just given for $`(a,b)`$ and $`(ma,mb)`$, the previous multiplication facts for $`a,b`$, and a fixed instance of distributivity and equality. These last facts may be stated with all variables bare, as in

```math
u+v=w\ \land\ xu=r\ \land\ xv=s\ \land\ r+s=t
\ \longrightarrow\ xw=t.
```

There are $`\ell=\lfloor\log_2 m\rfloor`$ doublings and at most $`\ell`$ additions of one. All unit pairs can go in the group for 1, of size $`O(1+\ell)`$. Pairs for a scaled addition of one can go to $`m`$, again at most $`\ell`$ of them. The $`2\ell`$ doubling pairs each cost at most a factor of 2. Merging groups or dropping duplicates only helps. The fixed facts have fixed cost. Thus the proof has $`O(1+\ell)`$ lines and

```math
J\le C(1+\ell)^2 2^{2\ell}\le C(1+\ell)^2 n
```

for an absolute constant $`C`$.

The product can be arbitrarily large on a single induction axiom. A formula can have occurrences of its induction variable under every run length from 1 through $`r`$, giving the whole first list in the earlier example. Thus the periodicity theorem gives no automatic bound for the unrestricted question.

## Review record

Session 16 independently reviewed the text above on 27 December 2026. The SHA-256 below covers the file before this review section was appended and the notation for the least common multiple was adjusted for GitHub rendering.

> Checked SHA-256 e05294cfa745af580e5fa1c45d7e1f051678c8ecca829d8864fc25d76c51366f, using the prior proof transformation. I found no gap. A zero deletes a maximal S run only, retaining a nonsuccessor root below it. Leading and substituted runs can vanish but there is no new join. The template increments are preserved and merged assignment costs only decrease. The determinant expansion allows one separate term per assigned summand, including doubled rows. The residual point after flooring has a ≤3H², and a simple path modulo p adds at most (p−1)H, giving a progression starting strictly below 4H². Each occupied residue is covered beyond that threshold. A fixed addition proof uses only {1,a} before the last {a,b}. Distributivity with bare positions does not add a variable run cost. Scaled increments are assigned to m, the others to 1, and at most 2ℓ doubled pairs give a factor at most 4^ℓ≤n. Both the consistency and squaring lower bounds follow. Written argument only, no priority or formal review.
