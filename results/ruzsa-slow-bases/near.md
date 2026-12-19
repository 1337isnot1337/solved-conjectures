# Pairs from nearby stages

Fix the choices preceding the Bernoulli variables in the [construction](setup.md). Write $`t=j-k`$, $`0\le t\le T`$. Use subscripts 1 for stage $`k`$, 2 for stage $`j`$, even when the two coincide. All implicit constants in the expected counts and maximum weights below are absolute. The large fixed arity bound of the [schedule](schedule.md) is absorbed in those constants.

## 1. The graphs

For an integer $`n\in[X,16X]`$ we need to bound counts of pairs $`a_1+a_2=n`$. A vertex is one random variable, specified by stage, key and corrected quotient $`w`$. An edge contributes its weight if both variables are one. Parallel edges add their weights. We temporarily allow loops.

We construct upper graphs which include the actual pairs and possibly additional ones, and, when $`k=j`$ and $`4X\le n\le8X`$, a lower graph using actual pairs only. For a fixed target take the union of all the upper graphs over $`0\le t\le T`$, keeping the stages in the vertex labels. The claims are as follows.

- Apart from loops, the expectation at gap $`t`$ is $`O(g\,2^{-t/2})`$ in the upper graph. The lower graph has expectation $`\gg g`$.
- In the union, a single edge has weight $`O(d^{0.01})`$. The number of neighbors of any vertex is $`\exp(O(d^2))`$ or smaller. Loops have total weight $`D=o(g)`$, even without sampling.
- The number of different unions as the target varies, and likewise the number of different lower graphs, is at most

```math
 \exp(j/d^{0.18}).
 \tag{1}
```

The third assertion, proved in [the list count](lists.md), is why it helps to use a corrected quotient and share variables. A graph counting only actual pairs with no relaxation of the interval endpoints is not required to have this property.

## 2. Unchanged low modulus

Suppose $`L_1=L_2=L`$ with all prime powers unchanged. The only changes allowed are the ones in the schedule. First list the ordered pairs $`l_1,l_2`$ of admissible full low residues with sum $`n\bmod L`$. This includes the auxiliary tests. The [raw count](fields.md) and bounded auxiliary counts give at most $`C R S_1 S_2`$ pairs and, for the same stage, at least $`c R S_1^2`$. The latter uses that the auxiliary coordinate covers every target for **each** choice of the two points.

For each pair put $`e=(l_1+l_2-[n]_L)/L\in\{0,1\}`$. Make an edge for each choice of corrected indices satisfying

```math
 w_1+w_2=\lfloor n/L\rfloor-e+c_1(l_1)+c_2(l_2).
 \tag{2}
```

In the upper graph use the full ranges $`0\le w_i\le 10H_i`$. This covers all actual choices, since the corrections are $`o(H_i)`$. Give each edge weight one before merging parallel edges. There are at most $`O(H_1)`$ choices per pair. In the lower graph restrict both $`w_i`$ to $`[3H_1/2,7H_1]`$. These choices correspond to actual integers in the interval of the stage. For $`4X\le n\le8X`$ there are $`\gg H_1`$ choices per pair, by (2) and the uniform bound on the corrections. All representations counted in the lower graph are distinct as ordered pairs of integers.

Multiplication by $`\rho_1\rho_2`$ now gives the claimed expectations up to the issue of loops, since $`H_1/H_2=2^{-t}`$. For a loop, $`k=j`$ and $`2i\equiv n\bmod R`$, leaving at most two rows. For fixed rows, the number of low pairs is at most $`D`$ by guessing carries, labels, field solutions and auxiliary residues solving the sum. Equation (2) with $`w_1=w_2`$ has at most one choice. Thus deleting loops costs at most $`D`$ pairs.

Two vertex keys prescribe all ordinary carries by the bins, and prescribe the labels. Hence there are at most $`C 2^{\max(r_1,r_2)}`$ possible ordered low pairs by Part 3 of the field argument. For a single key the partner row is fixed. Guessing all labels, carries and roots costs at most $`D`$ for that gap, after which there are only boundedly many auxiliary residue pairs and (2) determines the partner index. This proves the weight and degree assertions in this case. Merging reverse orientations in a self graph costs at most two.

## 3. Crossing the addition or removal of a prime factor

Suppose now that one low modulus is $`L`$ and the other $`PL`$. Temporarily write $`a,b`$ for the sides with smaller and larger **modulus**, respectively, and use $`X_a,X_b`$ for their physical scales. Either can be earlier. Here $`P=p^2`$ adds a new group of one pair to an ordinary prime, or $`P=\sigma^2`$ inserts a frozen auxiliary coordinate. Take $`\ell,U,C`$ from Part 5 of the schedule. For integer representatives $`l_a,l_b`$ of the two low residues **reduced modulo** $`L`$, put $`e=(l_a+l_b-[n]_L)/L`$.

The extra digit pair on side $`b`$ is a number $`z'`$ modulo $`P`$. It ranges over a known set of size at most $`s_p\sqrt P`$ depending on its row, or at most $`C_0\sqrt P`$ for a frozen auxiliary coordinate. It is specified by its part of the key, because the new horizontal coordinate is marked and its linear couplings are zero. Write $`u'=[U^{-1}z']_P`$. The full low residue on side $`b`$ equals

```math
 l_b+L [u'-C(l_b)]_P.
```

The actual corrected indices therefore satisfy

```math
 w_a+P w_b=\lfloor n/L\rfloor-e+C(l_a)-[u'-C(l_b)]_P.
 \tag{3}
```

For the upper graph list just the pairs of **common raw** residues with the required sum, ignoring the shared auxiliary coordinates. For each pair use every allowed $`z'`$, including its key data. The shared auxiliary coordinates have bounded counts for any fixed pair of points, so they can be allowed for by an absolute multiplicative weight. We discuss a marked shared auxiliary coordinate below.

To bound the right side of (3), let $`f`$ be the carry out of the $`\ell`$ part in the ordinary sum of the two residues, with $`f=0`$ if $`\ell=1`$. Then

```math
 C(l_a)+C(l_b)\equiv
 U^{-1}\big(\lfloor [n]_L/\ell\rfloor+eU-f\big)\pmod P .
 \tag{4}
```

For both choices of $`e,f`$, use every right side in (3) consistent with this congruence and with the correction difference in $`[-P,P]`$. This gives an absolute number of options. Equivalently one chooses the right side within $`[-P,P]`$ of $`\lfloor n/L\rfloor-e`$ and congruent to

```math
 \lfloor n/L\rfloor+U^{-1}(\lfloor [n]_L/\ell\rfloor-f)-u'\pmod P .
```

Use $`0\le w_i\le10 H_i`$ on each side. No knowledge of the shared live shifts is needed for these enlarged lists. If a shared auxiliary coordinate is marked, it is frozen on both sides during the transfer. List its boundedly many solutions explicitly to supply the key data, with the same bounded allowance for any remaining shared coordinate.

Each fixed right side costs at most

```math
 O(1+\min(H_a/P,H_b))=O\big(\min(X_a,X_b)/(PL)\big)
```

choices, since $`P`$ is much smaller than either $`H_i`$. After including the extra group or auxiliary multiplicity, the full weighted edge count is

```math
 \ll R S_1 S_2 \sqrt P\,\frac{\min(X_a,X_b)}{PL}.
```

This gives the desired expectation because $`H_a H_b=X_a X_b/(P L^2)`$.

For a given vertex on side $`a`$, reducing (3) with (4) modulo $`P`$ leaves at most two choices of $`z'`$. For a given vertex on side $`b`$, that extra coordinate is already specified. Once a common raw pair and the extra coordinate are known, there are a bounded number of choices for the other index. Thus the same arguments with bins, labels and common carries as in Part 2 apply to the degree and edge weight. Enlarging the graph did not introduce $`\sqrt P`$ possible neighbors per vertex.

## 4. A row doubling

When $`R`$ doubles, use the same raw counting argument with both possible lifts of the smaller row residue and no correction. For each pair the relation for the indices is $`w_a+2 w_b=\lfloor n/L\rfloor-e-e'`$ with $`e,e'\in\{0,1\}`$, the second bit recording the lift of the large-side low residue from $`L`$ to $`2L`$. Include both guesses without using the actual low residues. This costs at most a constant in all upper estimates. The raw count in [the rotation argument](fields.md) already allows this choice of row ranges.

The schedule places all structural changes farther apart than the nearby window. One gap contributes at most $`D`$ neighbors per vertex, and summing over all these gaps still gives $`\exp(O(d^2))`$. The stage labels of the endpoints determine the gap, so summing over gaps does not increase the maximum edge weight.
