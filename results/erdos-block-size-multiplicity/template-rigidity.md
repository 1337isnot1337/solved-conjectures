# Stability of a transversal design under changes of blocks

This is a structural result toward [Erdős 734](https://www.erdosproblems.com/734), [issue 780](https://github.com/1337isnot1337/solved-conjectures/issues/780). It treats designs near a specified family of lines. The unrestricted problem is open. The proof is combinatorial and does not assume a field or group action.

## Theorem

Fix positive $`\alpha,\delta,B`$ and an integer $`D\ge2`$. There is an $`\varepsilon>0`$ depending only on these parameters with the following property for sufficiently large $`q`$.

Partition a point set into $`m`$ rows of $`q`$ points each, with $`\alpha q\le m\le q`$. Suppose we have a transversal design $`\mathcal L`$. Its lines meet each row once and every pair from distinct rows lies on exactly one line. There are $`q^2`$ lines and every point lies on $`q`$ of them, by counting with any two rows and with one other row, respectively.

Now partition all pairs from distinct rows into cliques, called blocks, of size at least two. Use at most $`Bq^2`$ blocks. Each block is assigned either to a containing line as a **fragment**, or to a collection $`\mathcal C`$ of **other blocks**, each meeting every line in at most $`D`$ points. A line may have any number of fragments, including zero. All blocks meet each row at most once.

Suppose some set $`P`$ of at least $`\delta q^2`$ points has the property that every point of $`P`$ belongs to at most $`\varepsilon q`$ other blocks. Then **all but $`O(q)`$ lines are present as whole blocks**. The implicit constant depends only on the fixed parameters.

In particular the size $`m`$ has multiplicity at least $`q^2-O(q)`$. Completing the pairs within rows has no effect on this conclusion.

## Two estimates

For any point subset $`S`$ write $`s_L=|S\cap L|`$. The incidence count and the count of pairs in distinct rows give
```math
 \sum_{L\in\mathcal L}s_L=q|S|,\qquad
 \sum_{L\in\mathcal L}(s_L-|S|/q)^2\le q|S|.
```
Indeed the second moment before centering is at most $`q|S|+|S|^2`$. In particular if $`|S|\ge\eta q^2`$, only $`O_\eta(q)`$ lines have fewer than $`\eta q/2`$ points of $`S`$.

We will also use an estimate on a single line. On a set of $`s\ge4`$ points let $`b`$ subsets meet pairwise in at most one point. Let $`a`$ be the largest subset size, interpreted as zero if there are none. The number $`U`$ of ordered pairs of distinct points not in any one subset satisfies
```math
 U\ge \tfrac14 s(s-a)-4sb.
```
If $`a\ge s/4`$, take pairs directed from outside a largest subset into it. Each other subset accounts for at most $`s`$ of these pairs. If $`a\lt s/4`$, the subsets of size at most $`2\sqrt s`$ account for at most $`4sb`$ ordered pairs. Write $`r`$ for the number of larger subsets and $`I`$ for their total size. Counting ordered pairs of these subsets at a point and applying Cauchy–Schwarz gives $`I^2\le s(I+r^2)`$. Since $`r\le I/(2\sqrt s)`$, we get $`I\le 2s`$. The larger subsets therefore account for at most $`aI\le s^2/2`$ pairs. Subtract from $`s(s-1)`$ to obtain the estimate.

## Finding many points with few omissions

For each line $`L`$ choose a fragment $`F_L`$ maximizing $`|P\cap F_L|`$, using the empty set if none exists. Write $`d(x)`$ for the number of lines through $`x`$ whose chosen fragment omits $`x`$, and $`w(x)`$ for the number of blocks in $`\mathcal C`$ through $`x`$. Define
```math
 T=\sum_{x\in P}d(x)=\sum_L\big(|P\cap L|-|P\cap F_L|\big).
```

For $`C\in\mathcal C`$ and any $`S`$ put $`k=|S\cap C|`$. Each pair on these $`k`$ points determines a line $`L`$. At least one of its endpoints is missing from $`F_L`$, by uniqueness of pair coverage. Charge the pair to one such endpoint. On this particular block each missing incidence takes at most $`D-1`$ charges. Consequently
```math
 k(k-1)\le 2(D-1)\sum_{x\in S\cap C}d(x).                         \qquad (1)
```

Apply the single-line estimate on $`P\cap L`$ with the restrictions of all fragments of $`L`$. Each unaccounted pair is in a block of $`\mathcal C`$, since no other line contains it. Omit the $`O_\delta(q)`$ lines having fewer than $`\delta q/2`$ points of $`P`$. Their combined contribution to $`T`$ is $`O_\delta(q^2)`$. The total of the error terms $`4sb`$ is at most $`4Bq^3`$. Summing and using (1) gives
```math
 \tfrac{\delta q}{8}T-O_{\delta,B}(q^3)
 \le \sum_{C\in\mathcal C}|P\cap C|(|P\cap C|-1)
 \le 2(D-1)\sum_{x\in P}d(x)w(x)
 \le 2(D-1)\varepsilon qT.
```
Take $`\varepsilon=\delta/(32(D-1))`$. We obtain $`T=O(q^2)`$. Choose a constant $`K`$ so that $`G=\{x\in P:d(x)\le K\}`$ has size at least $`\delta q^2/2`$. By (1), every block in $`\mathcal C`$ has at most $`J=1+2(D-1)K`$ points in $`G`$.

## Bounding all omissions outside a short list of lines

Set $`c=\delta/8`$. Declare a line exceptional if it has fewer than $`cq`$ points of $`G`$ in its chosen fragment, or more than $`cq/2`$ fragments in total. There are $`O(q)`$ exceptional lines. Indeed only $`O(q)`$ meet $`G`$ in fewer than $`2cq`$ points. Each remaining violation of the first condition costs at least $`cq`$ in $`T`$, and the second condition uses the bound on the number of blocks.

For **every** point $`x`$ let $`e(x)`$ count its missing incidences on nonexceptional lines. Such an omission leaves at least $`cq`$ potential partners in $`G\cap F_L`$. Each other fragment on $`L`$ containing $`x`$ takes at most one partner, since it intersects $`F_L`$ in at most one point. Thus at least $`cq/2`$ partners require blocks of $`\mathcal C`$. The sets of partners from different lines through $`x`$ are disjoint. This proves
```math
 Jw(x)\ge (cq/2)e(x).
```

Put $`Z=\{x:e(x)>0\}`$, $`R=\sum_x e(x)`$ and $`h_C=|Z\cap C|`$. Then $`|Z|\le R`$ and $`H=\sum_C h_C\ge cqR/(2J)`$, where the sums over $`C`$ are restricted to $`\mathcal C`$. We claim
```math
 \sum_C h_C(h_C-1)=O(qR).
```
For pairs on nonexceptional lines charge the underlying unordered pair to a missing endpoint as before. Each of the $`R`$ incidences has at most $`m-1`$ partners across **all** blocks. The exceptional lines contribute at most
```math
 \sum_{L\ {\rm exceptional}} |Z\cap L|^2
 \le 2q|Z|+O(q)(|Z|/q)^2=O(qR),
```
using the centered estimate for $`Z`$ and $`|Z|\le q^2`$. This proves the claim, including both orders.

Finally $`H^2\le Bq^2\sum_C h_C^2=O(q^2)(H+qR)=O(q^2 H)`$. Hence $`H=O(q^2)`$ and $`R=O(q)`$. Every nonexceptional line whose chosen fragment is not the entire line contributes at least one to $`R`$. Adding back the exceptional lines proves the theorem.
