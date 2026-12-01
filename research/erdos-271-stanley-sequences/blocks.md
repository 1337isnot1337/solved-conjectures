# An inverse theorem for identical residue blocks

Let $`S`$ be a finite-seed Stanley sequence normalized to start at zero. A nonnegative integer is **covered** by a set if it is $`2y-x`$ for two of its members $`x<y`$. Let $`H(S)`$ consist of integers outside $`S`$ that it does not cover. This is Rolnick's omitted set. It lies below the largest seed element by the greedy rule. Write $`h=\max H(S)`$, using $`h=-1`$ for the empty set. Write $`C=S(0)`$ for the integers with only zero and one as ternary digits.

**Theorem.** Let $`b\ge 2`$ and $`b>h`$. Suppose every nonempty interval block $`S\cap[bt,b(t+1))`$ has exactly the same residues modulo $`b`$. Equivalently, there are sets $`D\subseteq\{0,\ldots,b-1\}`$ and $`T\subseteq\mathbb N_0`$ with $`S=D+bT`$. Then $`S=C`$ or $`T=C`$. In both cases the sequence has Type 1 growth.

**Proof.** Both $`D`$ and $`T`$ contain zero and are three-term progression-free, since they appear in $`S`$ after scaling or translation. For $`u,v,r\in D`$ a congruence $`2u-v\equiv r\pmod b`$ has discrepancy $`2u-v-r`$ equal to $`0`$, $`b`$ or $`-b`$. Discrepancy zero forces $`u=v=r`$. Call a residue $`r\in D`$ protected when neither nonzero discrepancy occurs at $`r`$.

If $`r`$ is protected, a representation of $`bt+r`$ using two elements of $`S`$ must use the same low digit $`r`$ in both elements. Their high indices must consequently cover $`t`$ in the ordinary ordered sense. The converse holds by scaling and adding $`r`$. Membership also agrees, so

```math
t\in H(T)\quad\Longleftrightarrow\quad bt+r\in H(S).
```

Every $`t\ge1`$ gives $`bt+r>h`$. Zero belongs to $`T`$, hence $`H(T)`$ is empty. A progression-free set containing zero with empty omitted set is uniquely the greedy sequence from zero, by induction on the integer being considered. This gives $`T=C`$.

Suppose now that no residue is protected. At $`r=\max D`$ a positive discrepancy is impossible because $`2u-v-r\leq\max D-\min D<b`$. At $`r=\min D`$ a negative discrepancy is impossible by the corresponding lower bound. Thus both nonzero discrepancies occur. Neither $`1`$ nor $`-1`$ can then belong to $`2T-T-T`$. Indeed, combining a low discrepancy of one sign with a high discrepancy of the opposite sign gives an exact nonconstant three-term progression in $`S`$.

Fix $`t\in T`$ sufficiently large that $`bt>h`$. For each missing residue $`r\notin D`$ in the digit interval, $`bt+r`$ is covered in $`S`$. The two high indices of a covering pair have reflection equal to one of $`t-1,t,t+1`$. The first and third options contradict the preceding exclusion from $`2T-T-T`$. In the middle option, progression-freeness of $`T`$ forces both high indices to equal $`t`$. Hence $`r`$ has an ordered cover inside $`D`$. Every missing digit in the first block is therefore covered by $`D`$; scanning up from zero gives $`D=C\cap[0,b)`$. The sets $`S`$ and $`C`$ now agree below $`b`$, and every absent integer from $`b`$ onward is covered in either sequence. The same greedy induction gives $`S=C`$.

For $`S=D+bC`$, put $`m=\#D`$ and enumerate $`D`$ and $`C`$ in increasing order from index zero, as $`d_i`$ and $`c_j`$. Then $`a_{mj+i}=bc_j+d_i`$. The classical binary-to-ternary formula for $`c_j`$ gives liminf $`1/2`$ and limsup $`1`$ for $`c_j/j^{\log_2 3}`$. The corresponding limits for $`a_j/j^{\log_2 3}`$ are multiplied by $`b/m^{\log_2 3}`$. This proves the claimed alternative. ∎

**Consequence for constructions.** An attempted counterexample with one complete digit pattern in each occupied block fails as soon as a single such scale exceeds the largest omitted integer. This includes constructions with independent digit choices at every position in a fixed or varying radix, by grouping sufficiently many low positions into one block. It requires exact repetition of the low-digit pattern, even in the first block. Varying the pattern according to the higher digits is an open route.

Moy and Rolnick's [Theorem 2.4](https://arxiv.org/abs/1502.06013) constructs $`D+bC`$ from an already modular low-digit set. The inverse argument here takes an unspecified high set and derives the alternatives from ordered coverage and the signs of the two possible carries. The full growth dichotomy remains open.
