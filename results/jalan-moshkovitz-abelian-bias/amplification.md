# Arbitrarily small bias with distinct elements

**Theorem.** Let $H$ be a finite abelian group of order $N>1$ and $0<\epsilon<1$. With $L=\lceil\log_2 N\rceil$ and $R=\lceil\log_2(8/\epsilon)\rceil$, one can deterministically construct a symmetric **subset** of bias at most $\epsilon$ and size
```math
 O\!\left(L\epsilon^{-2}\exp\!\left(O\!\left(\sqrt{R\log R}\right)\right)\right).
```
The time is polynomial in $L$ and $1/\epsilon$ in cyclic coordinates, plus the cost of reading the requested precision. We may round the precision down to a power of two within a factor two. The identity is allowed. The extra factor is subpolynomial in $1/\epsilon$. Removing it remains open.

The [constant-bias construction](construction.md) already answers the question in §1.5 of [Jalan and Moshkovitz](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.24). At the level of multisets the $\epsilon^{-2-o(1)}$ consequence follows from [operator amplification, Theorem 1.2](https://arxiv.org/abs/2209.07024). We give the argument for the stated bound with **no repetitions**. We use the wide walk of Ta-Shma and the double conflict-free register schedule of [Cohen and Cohen, full version, §§5–6](https://eccc.weizmann.ac.il/report/2025/179/). The simultaneous arithmetic walk supplies a constant times inverse-square-root contraction, and the labels are designed to distinguish all sampled words.

## Parameters and the walk

All logarithms in parameter counts are binary. Set
```math
 w=\left\lceil\sqrt{R/\lceil\log R\rceil}\right\rceil+6.
```
Choose a prime $p\equiv1\pmod4$ at least $2^w$, of size $O(2^w)$. Put $\lambda=5/p$ and $\theta=p^{-6}$. Take the least integer $t\ge2$ for which
```math
 2^t\lambda^{t-1}\le\epsilon/2 .
```
Take $s=2\lceil\log(t+1)\rceil$ registers. Starting with the empty word, at stage $j$ concatenate the previous word, the two new symbols $2j-1,2j$, and the previous word again. After $s/2$ stages use the first $t$ symbols $c_1,\ldots,c_t$. Every contiguous interval of length at least two contains **two consecutive symbols each occurring once in that interval**. Indeed, an interval containing the central pair can use that pair. One meeting only one new symbol either contains two or more old letters on one side, where induction applies, or has length two with different letters. Intervals avoiding the pair inherit the property.

Take the degree $h$ of the square walk in [the layer construction](layers.md). This degree depends only on $p$. Choose the first $s$ primes $q_i\equiv1\pmod4$ above $h p^{24}$. For the [simultaneous walk](registers.md) use registers $Y_i$ of sizes $e_i=q_i(q_i^2-1)/2$. These sizes are polynomial in $p$. Indeed $s=O(\log R)=O(\log p)$, and the prime number theorem in the fixed progression $1\bmod4$ supplies the stated prime sizes for both choices. Trial division suffices within our time bound. Increase $p$ to the next admissible prime if the numerical inequality in the layer construction fails. It holds for all sufficiently large choices so this preserves $p=O(2^w)$.

Let $X$ be the outer set, $Y$ the product of the registers, and $d=p(p+1)$. Use the permutations and blocks on layers $0$ through $t$ from [the layer construction](layers.md). Identify $Y_i$ with the $e_i$ symbols of outer transition $A_i$ in any fixed order. A word consists of a starting state $(x_0,y_0)$ and $t$ successive choices among the $d$ simultaneous register updates. At step $j$ first make the chosen update to get $y_j$, then use register $c_j$ of $y_j$ to move from $x_{j-1}$ to $x_j$. The output is
```math
 b(y_0)+\sum_{j=0}^t f_j(x_j)\ \in H ,
```
where $b$ is an arbitrary function and the layer labels $f_j$ allow any translation on each block.

## Uniform bias bound for all allowed labels

Use normalized counting measure and column vectors, with permutations acting by pushing mass forward. For a fixed nontrivial character $\chi$ let $D_j$ multiply by $\chi(f_j(x))$, let $U_j$ be the controlled outer permutation in step $j$, and let $K$ be the simultaneous register transition. Put $V_j=U_j D_{j-1}$. Since $K$ commutes with each $D_i$, the character average on all words is the matrix coefficient of
```math
 D_t V_t K\cdots V_1 K
```
from the unit vector with entries $\chi(b(y))$ to the constant unit vector. Let $P$ project onto functions constant in all registers. Since the final test is constant in them, we may insert $P$ immediately before applying $D_t$.

Write $K=P+Z$, where $`\|Z\|\le\lambda`$. Each coordinate averaging projection $P_i$ commutes with $Z$, since every update acts by a separate permutation in every register. For all register indices $a,b$ and all layers $j$,
```math
 \|A_b D_j A_a\|\le\|J D_j J\|+2\theta\le5\theta\le\lambda^4 ,
```
where $J$ averages over $X$. The first inequality telescopes the two replacements by $J$. This estimate uses only the mean bound and so holds separately at every layer.

Expand the $t$ occurrences of $K$. Read a term from right to left and use the final inserted $P$ as the last boundary. Before the first $P$, each step costs at most $\lambda$ in norm. Between two consecutive projections $P$ there are $g\ge1$ outer steps and $g-1$ copies of $Z$.

* For $g\ge2$, choose the consecutive unique register indices in this interval. For either index $i$, the two boundary projections contain $P_i$. Slide these two copies inwards up to the one step controlled by $i$, since all other operations in the interval commute with $P_i$. Compressing that step gives $P_i U_j P_i=A_i P_i$. Do this for both indices. The intervening $Z$ commutes with the outer-only operators after compression. The consecutive pair therefore gives the factor $\lambda^4$ just proved, in addition to the bound $\lambda^{g-1}$ on all the $Z$ factors. This interval costs at most $\lambda^{g+3}$.
* A run of $r$ consecutive intervals of length one is an ordinary product of averaged outer steps and diagonal multipliers on the range of $P$. Pairing adjacent steps gives a bound $\lambda^{4\lfloor r/2\rfloor}\le\lambda^{r-1}$.

There is at most one more run than the number of intervals of length at least two. Hence every term has norm at most $\lambda^{t-1}$, including the term with only $Z$ before the final projection. Summing the $2^t$ bounds proves bias at most $\epsilon/2$ for the list of words.

## Number of words

The count is $M=|X||Y|d^t$. Here $|X|\le Lp^{O(1)}$, $|Y|\le p^{O(s)}$ and $t=O(1+R/\log p)$. By minimality of $t$,
```math
 (p/10)^t\le (p/10)^2\,4/\epsilon,\qquad
 d^t\le (p/10)^{2t}\,200^t.
```
The first inequality follows directly by testing $t-1$ when $t>2$, and holds at $t=2$ as well. Thus
```math
 M\le L\epsilon^{-2} 2^{O(t+(s+1)\log p)}
 \le L\epsilon^{-2} 2^{O(\sqrt{R\log R})}.
```

## Making the outputs distinct and symmetric

If $N\le16 M^2$, use the [small-group algorithm](enumeration.md) directly. Otherwise each word has a distinct record consisting of $y_0$ and the visited blocks in their respective layers. Indeed, any two consecutive blocks determine their unique labeled outer edge by property 3. This recovers all outer vertices and the successive observed register values. Given $y_{j-1}$, the value observed in register $c_j$ after the update determines its label by injectivity in the [register lemma](registers.md). Induction recovers all the update choices.

Treat every value of $b$ and every translation on a time-specific block as a separate variable in $H$. Each word output $z_u$ is a fixed constant plus the sum of the variables in its record. For two distinct words the records differ at some position, so a variable occurs with coefficient $1$ or $-1$ in both their sum and their difference.

Write $T_2=\ker(2:H\to H)$. If it is nontrivial fix a nonzero $a\in T_2$, and otherwise set $a=0$. For each pair of distinct words forbid
```math
 z_u-z_v\in\{0,a\},\qquad z_u+z_v=0.
```
If $a=0$, also forbid $z_u=0$ for each word. Under independent uniform choices each individual equation has probability $1/N$ by the unit coefficient. The expected number violated is less than one.

This avoidance is deterministic by conditional expectation. In cyclic coordinates fix one variable coordinate at a time by halving its interval of possible residues and retaining a side of no greater conditional expectation. A single equation factors by coordinates. In modulus $m$, the sum of the terms still completely free is uniform on the subgroup of multiples of the gcd of $m$ and their coefficients, using gcd $m$ when none remain. With that gcd denoted by $g$, count the values $z$ in the current interval solving $c z=r\bmod g$ after subtracting the fixed terms. The corresponding fraction times $g/m$ is the conditional probability in this coordinate. A linear congruence and interval count suffice. This also handles coefficients two in a sum of two records. There are polynomially many variables and equations, and all fractions have polynomial bit lengths. The final number of violations must be zero.

For $z_u\notin T_2$ output $z_u,-z_u$. For $z_u\in T_2$ output $z_u,z_u+a$. The latter case occurs only when $a\ne0$. The exclusions ensure distinct elements, including across pairs, since $T_2$ is closed under addition and the other pairs lie outside it. The result is symmetric. Its character mean equals
```math
 \mathop{\mathrm{Re}}\mathbb E_u\chi(z_u)+
 \frac{\chi(a)-1}{2}\,\mathbb E_u[1_{T_2}(z_u)\chi(z_u)] .
```
If the second coefficient is nonzero, then $\chi$ is nontrivial on $T_2$. The indicator is the average of all characters trivial on $T_2$, so every character appearing after multiplication by $\chi$ is nontrivial. The list bound controls the second expectation by $\epsilon/2$, as it does the first. This proves bias at most $\epsilon$ on a genuine symmetric subset of size $2M$.
