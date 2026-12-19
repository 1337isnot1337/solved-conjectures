# Controlling the numbers of missing completions

[Spare-vertex theorem](SPARE.md) · [Primary choices](SLOTS.md) · [Completion](AUGMENT.md)

Use the notation and constants of the [spare-vertex theorem](SPARE.md). At each of the $`m`$ slots of a position outside the seed there can be one primary color and there will be three reserve alternatives. A **role** specifies one of these four places at a slot. Count roles with multiplicity. Blank primaries supply no choice.

## 1. Tests on whole blocks

Consider a block (pattern edge) $`e`$ entirely outside the seed. For a selection $`T`$ of one or two roles at different positions in it write $`Y_e(T)`$ for the number of completions to a missing tuple using one role per remaining position, divided by $`m^{r-|T|}`$. Use zero for an unavailable prescribed role. We will apply the tests first to the reserve roles alone and then to all roles. We ask that

```math
Y_e(T)\le a\quad (|T|=1),\qquad
Y_e(T)\le d\quad (|T|=2).
\qquad (1)
```

For a role $`z`$ at position $`v`$ we also want

```math
\sum_{e\ni v}Y_e(z)\le B.
\qquad (2)
```

We use the following weighted certificates, specifying the exact colors on their supports.

* For (1) with $`l=r-|T|`$ and threshold $`c=a`$ or $`d`$, take ordered sequences of $`h`$ missing completions disjoint in roles outside $`T`$. Use weight $`(2/(c m^l))^h`$. On failure there are at least $`c m^l/2`$ choices at each step, since the normalized cost of avoiding used roles is at most $`rh4^r/m=o(a)`$ as $`q`$ grows.
* For (2) use as the bad event that the sum exceeds $`B`$ **and** each summand is at most $`a`$. Take ordered sequences of $`h`$ missing completions through $`z`$ on **different** blocks through $`v`$, of weight $`(2/(B m^{r-1}))^h`$. At each step the remaining sum is at least the original sum minus $`ha=o(1)`$. Thus on this event the sum of satisfied weights is at least one. In fact for the same collection of terms, if we restrict to any subfamily of incident blocks with each summand at most $`a`$ and sum $`Y>B`$, their satisfied weight is at least $`Y/B`$, by retaining the full factor $`Y`$ in the first choice.

## 2. Reserve alone

Fix a successful seed. Initially take independent uniform choices from $`W`$ at each reserve role. In the reserve-only tests all pairs of colors in use are nondifficult (equal colors cannot lead to a missing tuple). We claim that the sums of certificate masses, weight times probability, at each test and through each variable are at most $`\exp(-c_*h)`$ for a constant $`c_*>0`$ when $`q`$ and then $`t`$ are sufficiently large.

For a fixed block test condition on the specified roles. The other choices are independent on disjoint supports. For each completion one has probability at most $`K_0/t`$ in the one-role case and $`K_0\theta`$ in the two-role case. In both cases the mean probability of a **first** completion, averaging all roles, is at most $`K_0/t`$. Hence a mass bound is

```math
\frac{2\cdot 4^r K_0}{ct}
\left(\frac{2\cdot 4^r}{c}
p_{|T|}
\right)^{h-1}.
\qquad (3)
```

Here $`p_1=K_0/t`$ and $`p_2=K_0\theta`$. The role counts per completion are at most $`(4m)^l`$. To bound incidence at a variable, allow all tests on its at most $`t`$ blocks and at most $`(4rm)^2+4rm`$ choices of prescribed roles per block. This costs only a polynomial in $`q`$ after the $`1/t`$ factor.

For a sum test condition on the root. Each completion contributes at most $`4^r K_0`$ after averaging and summing over blocks with the normalization, so the test mass is at most $`(2\cdot 4^r K_0/B)^h`$. Through a given variable off the root, specify the arm containing it in at most $`h`$ ways, its block in at most $`t`$ ways, and the root role in at most $`4rm`$ ways. This arm has the extra factor $`1/t`$ from the one-color bound, since its block is specified. The total thus costs only another polynomial in $`q`$. The constants $`\theta,B`$ were chosen to absorb these factors, proving the claim.

On a block with a nonempty seed part and a nonempty free part, additionally forbid **every** missing completion from the reserve roles with the seed choices fixed. Use weight one for each exact violation. The sum at a variable is at most $`(3m)^r\alpha^{1/4}`$ by [the seed loss estimate](START.md), and each such test can be taken to be a single violation.

The support sizes are at most $`r(h+1)`$. The [weighted local lemma](WITNESSES.md) gives an output distribution avoiding all these failures in which any $`j`$ prescribed reserve values have probability at most $`(2/w)^j`$. Draw from this distribution independently of the primary list draws given the seed and relations.

## 3. The union of primary and reserve roles

For all expectation statements count only successful seed outcomes. We claim that the total expected satisfied weight of (1) and (2) on all roles is at most

```math
t\exp(-c_*h)+o(t),
\qquad (4)
```

decreasing $`c_*>0`$ if needed. An expectation for (2) here is a count of the certificates themselves, without a requirement that the corresponding event occur.

First consider prescriptions for which the [sharp primary bound](SLOTS.md) holds, including all possible ones on a single whole block. On a support with $`i`$ primary and $`j`$ reserve specifications, the joint upper bound is

```math
(4/t)^i(2/w)^j .
```

This follows by applying the reserve bound conditionally first. Thus we may count with independent $`U_0`$ and uniform reserve draws, multiplying by at most $`(4(C+1))^{i+j}`$, and restricting prescribed colors to $`X_0`$ or $`W`$ as applicable. For the block tests require the root pair to be nondifficult: two difficult primary choices cannot occur on a whole block, and no difficult pair meets the reserve. We can drop the other restrictions for upper bounds after fixing the prescribed colors. In particular the mixed one- and two-color estimates from the [reserve construction](SPARE.md) apply. When two roles are prescribed we average the first completion including the second root color, using the one-color estimate.

The estimates of Section 2 now apply with $`4^r`$ replaced by $`A`$, absorbing both the role counts and the probability factors. There are at most $`t^2`$ blocks, with a polynomial in $`q`$ choices of prescriptions in (1) at each, and at most $`4mt`$ sum tests. The power in (3) with the enlarged constant and the analogous power for (2) are still exponentially small in $`h`$. This proves (4) for these prescriptions.

For the other prescriptions we use the crude bound $`t^{-i+o(1)}(2/w)^j`$, which costs $`t^{o(1)}`$ relative to independent draws, since $`q`$ is fixed. Only the distinct-block witnesses in (2) need this argument.

* For each root position, $`O_{r,h}(t^{h-1})`$ ordered block selections may have a witness overlap involving at least three blocks in [Section 4 of the list argument](SLOTS.md). Under product draws, conditional on the root value, the probability of all $`h`$ missing tuples is at most $`(K_0/t)^h`$, since the blocks are disjoint off the root.
* For any of the $`O(t^h)`$ ordered selections a remaining overlap requires two difficult color adjacencies across two blocks using two different off-root coordinates on each side. For a fixed pair of blocks and coordinates expose the first block and the root, then the two constrained coordinates in the second. They are primary, so their joint probability of meeting the requirements in the independent comparison is at most $`(\Delta/N)^2`$. Dropping the missing-tuple condition on this second block and using it on the other $`h-1`$ gives a bound $`(\Delta/N)^2(K_0/t)^{h-1}`$.

The number of slot and role choices and all weights are bounded in terms of the fixed parameters. Both contributions, even with the crude loss and summing over root positions, are $`o(t)`$. This proves (4).

## 4. Blocks meeting the seed

Finally, the expected total number of missing tuples using the seed and at least one primary choice is $`o(t)`$. Indeed in such a tuple two primary colors cannot be difficult. The rule for their relation would already guarantee the edge. For any given nonempty proper seed subset of a pattern edge, use the sharp conditional list bound on the primary slots and the conditional reserve bound. With the seed colors prescribed this costs at most a constant times the mixed probability of a missing completion. To average the seed colors, require the corresponding initial marks, ignoring their survival. Their colors have product uniform law on $`X_0`$, and the probability of the initial marks contributes at most $`\alpha`$. The average missing probability is $`O(1/t)`$ by the one-color estimate and domination of each additional draw on $`X_0`$ by twice $`U_0`$. There are $`O(t^2)`$ pattern edges with boundedly many choices of the roles at each, so the claim follows.
