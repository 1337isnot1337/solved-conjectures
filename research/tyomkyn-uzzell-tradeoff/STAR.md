# A second saving from sharing an active part

This sharpens [the many-pivot bound](MULTI.md) for [issue 1659](https://github.com/1337isnot1337/solved-conjectures/issues/1659). Use its notation, size interval and written inputs, in particular Cinna Davis's [rigidity lemma](WINDOW.md#1-rigidity-of-the-main-choices). Fix $`r\ge4`$, $`d=r-1`$, $`q=r-2`$, $`p=r-3`$, $`2/r\lt\alpha=c\log_2 d\le1`$, $`k=\lceil r\alpha\rceil`$ and $`B=\lfloor\alpha n\log_d n\rfloor-t_r(n)+t_r(n-k)`$.

**Theorem.** For $`d^{m-\xi}\le\alpha n/k\le d^m`$ as $`n`$ tends to infinity, the maximum number $`S`$ of vertices without twins satisfies

```math
 S=\frac{B+kq^m+\binom{k-1}{2}m p^{m-1}}{m-1}
      +O_{r,\alpha}\left(m+\frac{p^m}{m}\right).                 \tag{1}
```

For $`r\ge5`$ this identifies the next term, of order $`p^m`$. In these ranks, for every extremal graph and every choice of distinct representatives as in Section 2, the resulting map $`f`$ has indegrees $`k-1,1,0,\ldots,0`$ up to permutation. In particular all but one pivot direct their main family of additional users into the same active part. At $`r=4`$ we obtain an error of order at most $`m`$ after the $`kq^m`$ numerator term. The separate bound on the saving $`\Pi`$ below still applies in that rank.

## 1. The construction

Use [the construction in MULTI.md](MULTI.md#1-construction) with a different function. Take $`f(1)=2`$ and $`f(i)=1`$ for every other active label $`i`$. As before, include all $`q^m`$ words avoiding $`i`$ in part $`f(i)`$ and give those users contact with $`z_i`$. One word may receive several such contacts. Each is counted separately in the $`kq^m`$ saving.

In part 1 also assign one additional user for each of the following choices. Take two different active labels $`i,j\ne1`$ as an unordered pair and choose a position $`s`$. Omit **both** $`i,j`$ in this position. In every other position choose one omission from the $`p`$ labels other than $`1,i,j`$. This user sees exactly $`z_1,z_i,z_j`$. Each such user saves one edge since it has $`m+1`$ omissions at three contacts. Their total number is $`J=\binom{k-1}{2}m p^{m-1}`$.

Take

```math
                 h=\left\lfloor\frac{B+kdm-rd\binom m2+kq^m+J}{m-1}\right\rfloor
```

users, distributed as evenly as possible across active parts, counting the new users in this total. The fit follows as in (3) of [MULTI.md](MULTI.md) since the prescribed users occupy $`O_r(q^m+m p^m)`$ places. The new saving pays for this value of $`h`$ in the edge count.

The clique argument is unchanged. The only users seeing $`z_i`$ outside its own part lie in part $`f(i)`$ and always miss at least one of the $`q`$ marks other than labels $`i,f(i)`$ per coordinate. The single omissions of a new user remain blocked by $`z_1`$ and the rest of its coordinate there. For the double omission, to block adding the edge to label $`i`$ use $`z_j`$, a user in part $`j`$ omitting label 1 at $`s`$, and the $`p`$ marks other than $`1,i,j`$ there. These form a common $`d`$-clique. Interchange $`i,j`$ to block the other edge. Saturation therefore preserves all distinctions by omissions. This proves the lower bound in (1) with error $`O_r(m)`$.

## 2. A first recipient for every pivot

Take an extremal graph and choose the distinct representatives in [MULTI.md, Section 2](MULTI.md#2-accounting-in-an-extremal-graph). Recall that $`N_i`$ counts representatives in other active parts with just $`z_i`$ and their own pivot, and exactly $`m`$ cross omissions to marks. By (4) there and the first construction we have $`\Pi\ge kq^m-O_r(m^2)`$. By (5) and (6), for every $`i`$,

```math
                         N_i\ge q^m-O_r(m^3p^m).                  \tag{2}
```

In the topological orders of [Section 4 of MULTI.md](MULTI.md#4-acyclic-orders-for-each-pivot) the first label must be the same in every coordinate. Otherwise one label has $`q`$ successors at some position and $`y\le q-1`$ at another. The arithmetic-geometric mean inequality for this label loses at least $`(q^{m/2}-y^{m/2})^2/m`$, by replacing the two powers by two copies of their geometric mean before applying the inequality. This contradicts (2) since $`p=q-1`$. The first label, denoted $`f(i)`$, is active. Indeed all other labels together supply only $`O_r(p^m)`$ representatives.

Call $`j=f(i)`$ the first recipient of $`i`$. Among the representatives counted by $`N_i`$ from part $`j`$, all but $`O_r(m^3p^m)`$ words on the $`q`$ labels outside $`i,j`$ occur. Thus one can prescribe any two positions of such a word. It follows that every $`E_{is}`$ shares all $`q`$ marks of the other labels with one coordinate of part $`j`$, and the coordinates correspond bijectively. Indeed any such mark can be a prescribed miss, so belongs also to the family for $`j`$ since the representative has only $`m`$ misses. This accounts for all $`qm`$ common-label marks of the latter family. A single coordinate of $`j`$ cannot contain such marks from different coordinates of $`i`$, since both could be prescribed as misses. This is the alignment argument of [DOUBLE.md](DOUBLE.md#3-the-two-families-must-share-all-common-labels).

## 3. Counting the users with a double omission

It remains to estimate $`N_*`$ in (5) of [MULTI.md](MULTI.md). Fix a part $`a`$ and a triple of contacts $`z_a,z_i,z_j`$. Its representatives in $`N_*`$ have exactly $`m+1`$ missed cross marks.

**One spare omission.** For any given $`m`$ marks, at most $`O_r(1)`$ such representatives miss all of them. Indeed their additional missed marks must be distinct by the choice of representatives. Take one representative $`x`$ and its extra miss $`y`$. Use a common $`d`$-clique witnessing the missing edge $`xy`$. Any other representative in this group sees $`y`$. It sees every witness pivot and every unmarked nonuser in the witness. Each witness mark excludes at most one other representative by its extra miss, since the witness marks are seen by $`x`$. Each witness user excludes at most one other representative since a missing user pair must be in a common component of $`R`$. All witness part vertices lie outside $`a`$. A representative seeing the whole witness would give a forbidden clique, so the group has size at most $`1+d`$.

**Other first recipients.** Suppose $`b=f(i)\ne a`$. In each $`E_{is}`$ the representative from $`a`$ must miss a mark whose label is neither $`a`$ nor $`b`$. Otherwise choose a representative counted in $`N_i`$ in part $`b`$ omitting $`a`$ at $`s`$. Both users see the remaining $`d-2`$ marks, as does an ordinary single in $`i`$. The representatives are adjacent to one another and to this single, giving a forbidden clique with $`z_i`$.

There are $`d-2=p`$ choices per position for such a missed mark. Selecting one per coordinate gives a set of $`m`$ marks. By the spare-omission bound there are $`O_r(p^m)`$ representatives in this case. The same holds if $`f(j)\ne a`$.

**Coincident first recipients.** Now $`f(i)=f(j)=a`$. Index both families by their alignment with the coordinates of $`a`$. At each position a representative must miss a mark of $`E_{as}`$ other than $`i`$, and one other than $`j`$, by the contact requirements for $`i,j`$. It therefore misses a mark of $`E_{as}`$ outside $`i,j`$ or misses both $`i,j`$. When the first alternative holds at every position the spare-omission argument again gives $`O_r(p^m)`$. Otherwise the $`m+1`$ misses consist of the pair $`i,j`$ at exactly one position and one of the $`p`$ remaining labels at every other position. There are at most $`mp^{m-1}`$ such types.

Put $`b_a=|f^{-1}(a)|`$. Combining these estimates with (5) and (6) of [MULTI.md](MULTI.md) gives

```math
 \Pi\le kq^m+\left(\sum_a\binom{b_a}{2}\right)mp^{m-1}+O_r(p^m).
```

The $`b_a`$ sum to $`k`$ with each at most $`k-1`$. Moving a unit from a positive entry to another entry at least as large and below the cap strictly increases the sum of binomial coefficients. Its maximum is thus $`\binom{k-1}{2}`$, attained only by $`k-1,1,0,\ldots,0`$ up to permutation. Substituting the resulting bound on $`\Pi`$ into (4) of [MULTI.md](MULTI.md) proves (1). For $`p\ge2`$, losing even one unit in the coefficient costs $`mp^{m-1}`$ edges, more than the $`O_r(p^m+m^2)`$ error in the comparison with the construction. This proves the asserted necessity of a common first recipient for $`k-1`$ pivots.

## Lean verification of the finite inequalities

[`TwinRecipients.lean`](TwinRecipients.lean) checks four statements. Fix a pivot in [Section 4 of MULTI.md](MULTI.md#4-acyclic-orders-for-each-pivot). Use the $`q+1`$ other labels and $`m>0`$ coordinate orders. Give label $`a`$ rank $`u_{sa}`$ equal to the number of labels after it at coordinate $`s`$. Thus the first label has rank $`q`$. For each $`a`$ take a set of distinct words in which the letter at each coordinate has lower rank than $`a`$. Let $`N`$ be the sum of the set sizes and put $`P=\sum_{j=1}^q j^m`$.

* `word_bound` proves $`N\le P`$. For any label $`a`$ and positions $`s,t`$, `word_gap` proves $`m(P-N)\ge (\sqrt{u_{sa}^m}-\sqrt{u_{ta}^m})^2`$.
* `first_recipient` proves that all orders have the same first label if $`m(P-N)\lt(\sqrt{q^m}-\sqrt{(q-1)^m})^2`$. The strict inequality follows here for large $`m`$ from (2) and $`p=q-1`$.
* For a fixed-point-free map on $`k\ge3`$ labels, `shared_pairs` proves $`\sum_a\binom{b_a}{2}\le\binom{k-1}{2}`$ and the equality condition of Section 3. Without a common recipient of $`k-1`$ labels, every fiber has at most $`k-2`$ members. Twice the sum is then at most $`k(k-3)\lt(k-1)(k-2)`$.

The proof uses Mathlib's `Fintype.card_piFinset`, `Real.geom_mean_le_arith_mean`, `Finset.card_eq_sum_card_fiberwise` and `Nat.choose_succ_right_eq`. The graph arguments giving the orders, the assignment of words to representatives, the asymptotics and the twin counts remain written proofs.

From the repository root with the pinned Lean dependencies built, run

```sh
cd lean
lake env python3 -I -B ../research/tyomkyn-uzzell-tradeoff/verify_representatives.py
```

The [verifier](verify_representatives.py) compiled both this module and the [representative lemma](TwinRepresentatives.lean) with warnings as errors. It checked all five signatures and replayed both modules with `leanchecker`. Lean 4.35.0 with [Mathlib at `56a00585`](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679) reported only `propext`, `Classical.choice` and `Quot.sound`.

## Checks and limits

Run `python3 -I -B check_star.py`. The [checker](check_star.py) uses [the first construction tests](check_multi.py) for the modified word families. It checked 11 graphs in ranks four through six up to order 540, including 2,898 prescribed omissions. It also enumerated all 296,674 functions without fixed points for $`3\le k\le7`$, testing the maximum coefficient and equality condition.

The two constructions and the counting argument were developed in parallel with a separate Codex review. This is a written proof using the same [representative lemma](TwinRepresentatives.lean) as the first term. The graph checks do not assert small-order optimality. The [rank-four refinement](RANKFOUR.md) leads to exact integer counts for [three](TRIPLE.md) and [four](PAIRS.md) active parts in that rank. The integer minimum in higher ranks with at least three active parts remains open.
