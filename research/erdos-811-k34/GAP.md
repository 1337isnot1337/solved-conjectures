# Counting copies through the vertices set aside

OpenAI Codex and Cinna Davis, 27 December 2026

This is a research note toward [issue 3072](https://github.com/1337isnot1337/solved-conjectures/issues/3072). In balanced colorings of the complete graph on $`12d+1`$ vertices with degree $`d`$ in each of twelve colors, let $`R`$ count rainbow copies of $`K_{3,4}`$ by their unordered parts. The positive integer $`d`$ tends to infinity through even numbers.

Use the following symmetric Latin square $`L`$ with both points and colors indexed by $`\mathbb F_{11}\cup\{\infty\}`$. Write $`D=\infty`$. The diagonal is $`D`$ and each finite color $`c`$ is on the pairs
$$
 \{D,c\},\qquad \{c+r,c+2r\}\quad(r\in\{1,3,4,5,9\}).
$$
This is [the table of Javi Lopez in his field coordinates](https://github.com/Javilop/erdos-811-bicliques/blob/ce280755b144f9bd8c643b74710f342fa1500d16/supplements/multiplicity/paper.tex#L334-L355).

**Theorem.** Under the hypotheses of [the lower bound in the multiplicity supplement](https://github.com/Javilop/erdos-811-bicliques/blob/ce280755b144f9bd8c643b74710f342fa1500d16/supplements/multiplicity/paper.tex#L111-L135), one has
$$
 R\ge (110+p-o(1))d^6,\qquad p=12!/12^{12}.
$$
Recall those hypotheses. For a fixed $`0<\rho\le1`$ let $`\beta=\rho^5/10^6`$. There are disjoint sets $`V_i`$ with $`\sum_i\max(0,d-|V_i|)\le d/2`$. For each pair $`i,j`$, possibly equal, all disjoint $`X\subset V_i`$ and $`Y\subset V_j`$ of size at least $`\beta d`$ have at least $`\rho|X||Y|`$ edges of color $`L(i,j)`$ between them. Here subset includes equality. The earlier lower bound is $`(110-o(1))d^6`$, and the [construction there](https://github.com/Javilop/erdos-811-bicliques/blob/ce280755b144f9bd8c643b74710f342fa1500d16/supplements/multiplicity/paper.tex#L86-L94) has leading coefficient $`545/4`$.

## A matrix associated to one vertex

For a word $`y=(y_i)`$ of twelve colors indexed by the points, let $`f(y)`$ be the number of rainbow rectangles obtained by appending $`y`$ to $`L`$ as a new row and using that row. Count both orientations. More explicitly, for each $`k\in\{3,4\}`$ choose a set $`J`$ of $`k`$ columns and a set $`I`$ of $`12/k-1`$ old rows. Count one when $`L[I,J]`$ together with $`(y_i:i\in J)`$ uses all twelve colors. Allow $`I`$ and $`J`$ to intersect.

For a doubly stochastic matrix $`M`$ with rows indexed by points and columns by colors, draw the $`y_i`$ independently with probabilities $`M(i,\cdot)`$. Define
$$
 F(M)=\mathbb E f(y),\qquad T_{ij}=M(i,L(i,j)),\qquad
 \sigma_j=\sum_i T_{ij},\qquad \lambda=12-\max_j\sigma_j .
$$
The quantity $`\lambda`$ is the minimum over old rows of the expected number of mismatches with that row.

We will use the bound
$$
 F(M)\ge\kappa\lambda,\qquad \kappa=p/11 .\tag{1}
$$
Here are the two finite facts about $`L`$ used in its proof. Both are from the multiplicity supplement of Lopez.

* [Among permutation words](https://github.com/Javilop/erdos-811-bicliques/blob/ce280755b144f9bd8c643b74710f342fa1500d16/supplements/multiplicity/paper.tex#L371-L389) only the twelve old rows have $`f(y)=0`$.
* If $`y`$ is obtained by changing a single position $`i\ne j`$ in old row $`j`$, then $`f(y)\ge16`$ by the [specified-edge count](https://github.com/Javilop/erdos-811-bicliques/blob/ce280755b144f9bd8c643b74710f342fa1500d16/supplements/multiplicity/paper.tex#L391-L416). In fact each completion with the specified edge at the corner gives a rectangle with the new row, transposing the array if necessary. The location of the changed entry is fixed. A rectangle cannot use another copy of row $`j`$ since there are at least two unchanged columns.

The probability that $`y`$ is a permutation is the permanent of $`M`$, hence at least $`p`$ by the [van der Waerden permanent theorem](https://arxiv.org/pdf/0711.3496#page=9). The old row $`j`$ has probability $`p_j=\prod_i T_{ij}`$ by symmetry of $`L`$. Every one-position change is a nonpermutation, and the sets of words obtained this way from different rows are disjoint because distinct old rows differ in all twelve positions. Consequently
$$
 F(M)\ge p-\sum_j p_j+
 16\sum_j\sum_{i\ne j}(1-T_{ij})\prod_{k\ne i}T_{kj}.
$$
Each column satisfies
$$
 \sum_{i\ne j}(1-T_{ij})\ge\sum_{i\ne j}M(i,D)=1-T_{jj}.
$$
Indeed, $`L(i,j)\ne D`$ in these positions. Thus the sum on the left is at least $`(12-\sigma_j)/2\ge\lambda/2`$.

If $`\lambda\ge1/8`$, bound each product in the double sum from below by $`p_j`$. This yields $`F(M)\ge p+(8\lambda-1)\sum_j p_j\ge p`$, enough since $`\lambda\le11`$. Otherwise choose a maximizing $`j`$ and keep just its single-change contribution. There every product is at least $`1-\sum_i(1-T_{ij})=1-\lambda`$. This gives $`F(M)\ge8\lambda(1-\lambda)\ge7\lambda`$, proving (1).

## The integer constraint

Work on a sequence with $`R/d^6`$ tending to a finite lower limit. The stability conclusion in the theorem of Lopez cited above gives a new partition into twelve sets of sizes $`d+O(1)`$ with $`O(d)`$ errors, meaning edges whose color differs from the corresponding entry in $`L`$. Fix $`0<\epsilon<1/10`$. Set aside every vertex incident with more than $`\epsilon d`$ errors. The number $`h`$ of such vertices is $`O_\epsilon(1)`$. Call the remaining vertices ordinary and their sets $`U_i`$. Pass to a subsequence fixing $`h`$ and the integers $`a_i=|U_i|-d`$. Then $`\sum_i a_i=1-h`$.

Label the vertices set aside by $`u=1,\ldots,h`$. Let
$$
 M_u(i,c)=\lim\frac{\#\{v\in U_i:\operatorname{color}(uv)=c\}}d.
$$
Take a further subsequence for these and the other finitely many bounded quantities below. These matrices are doubly stochastic by the set sizes and degree conditions. Denote their associated arrays and parameters by $`T^u,\sigma^u,\lambda_u`$.

Let $`E`$ be the limit of the number of ordinary errors colored with a finite color, divided by $`d`$. Include errors within ordinary sets. Write $`X_{ij}=X_{ji}`$ for the limiting number of errors of any color between $`U_i,U_j`$ divided by $`d`$ for $`i\ne j`$. For a finite color $`c`$, let $`Y_{ic}`$ be the corresponding limit for incidences of ordinary errors of actual color $`c`$ at vertices of $`U_i`$. An internal error is counted twice in that set. Thus $`\sum_{ic}Y_{ic}=2E`$.

Define $`A_{ij}=a_j+\sum_u T^u_{ij}`$ for all $`i,j`$. Its row sums are one. For $`i\ne j`$ and $`c=L(i,j)`$, summing the degrees of color $`c`$ over $`U_i`$ gives
$$
 d|U_i|=|U_i||U_j|-dX_{ij}+dY_{ic}+d\sum_u T^u_{ij}+o(d).
$$
Indeed, the prescribed neighbors of this color all lie in $`U_j`$, and the new incidences come from errors and the vertices set aside. Subtracting and dividing by $`d`$ gives $`A_{ij}=X_{ij}-Y_{ic}`$. Hence
$$
 \sum_{i<j}|A_{ij}-A_{ji}|\le 2E.
$$
Every column sum is consequently at most $`1+2E`$.

For each $`u`$, choose an index maximizing $`\sigma^u_j`$, and let $`b_j`$ count the choices at $`j`$. Since the integers $`a_j+b_j`$ sum to one, some $`j`$ has $`a_j+b_j\ge1`$. For this column,
$$
 1+2E\ge 12a_j+\sum_u\sigma^u_j\ge
 12(a_j+b_j)-\sum_u\lambda_u.
$$
This proves the key constraint
$$
 \sum_u\lambda_u\ge 11-2E.\tag{2}
$$
It does not assume that the vertices set aside were assigned to their closest types in the partition.

## Two disjoint counts

Let $`B`$ be the limit of the number of ordinary internal errors divided by $`d`$. They all have finite color. The number of ordinary edges of color $`D`$ between distinct sets is at least
$$
 \frac{(12d+1)d}{2}-hd-\sum_i\binom{d+a_i}{2}+(B+o(1))d
   = (11/2+B+o(1))d.
$$
This is the subtraction of Lopez with the missing internal incidences retained as edges. Each such cross edge has twenty completions at the level of types. Each ordinary cross error of a finite color has at least sixteen. These are [the specified-edge counts of Lopez](https://github.com/Javilop/erdos-811-bicliques/blob/ce280755b144f9bd8c643b74710f342fa1500d16/supplements/multiplicity/paper.tex#L393-L416). They include both possible orientations, keeping the endpoints fixed.

For each completion choose five further vertices of the prescribed types, requiring that all other cross edges be correct. Before exclusions there are $`d^5+O_\epsilon(d^4)`$ choices. Coincidences and errors between free positions cost $`O_\epsilon(d^4)`$ because there are only $`O(d)`$ errors. The five other cross edges at the two fixed endpoints together cost at most $`5\epsilon d^5+O_\epsilon(d^4)`$. The only error across the copy identifies the fixed edge. The free types on each side are distinct and recover the choices. Thus ordinary copies contribute to the limiting lower bound at least
$$
 (1-5\epsilon)\big[20(11/2+B)+16(E-B)\big]\ge(1-5\epsilon)(110+16E).
$$

Now count copies containing exactly one vertex $`u`$ set aside and using only correct ordinary cross edges. For each $`I,J`$ as in the definition of $`f`$, choose ordinary vertices of the indicated types, with those in $`J`$ opposite $`u`$. For any prescribed colors $`y_i`$ on those $`k`$ edges, there are
$$
 d^6\prod_{i\in J}M_u(i,y_i)+o(d^6)
$$
choices. Coincidences and ordinary errors cost $`O_\epsilon(d^5)`$ by the same argument. Distinct types on each side ensure that no choices are counted twice. Summing over the rainbow choices yields a contribution $`F(M_u)`$ after division by $`d^6`$ and passage to the limit. This count is disjoint for different $`u`$ and from the ordinary count.

Combining (1) and (2) therefore gives
$$
 \liminf R/d^6
 \ge 110(1-5\epsilon)+11\kappa+
 \big[16(1-5\epsilon)-2\kappa\big]E
 \ge 110(1-5\epsilon)+11\kappa .
$$
The last expression is independent of the subsequence and of $`h`$. Letting $`\epsilon`$ decrease to zero proves the bound. The gain over 110 is small. It establishes a strict gap from that coefficient under these hypotheses. The optimal coefficient near this table and the unrestricted existence problem remain open.
