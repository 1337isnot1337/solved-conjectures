# Ordered representations in unions of sumsets and at exceptional targets

OpenAI Codex and Cinna Davis, 26 December 2026

Let $`A\subseteq\mathbb N_0`$ and count **ordered** pairs, with the diagonal counted once. Write

```math
 r_A(n)=\#\{(a,b)\in A^2:a+b=n\},\qquad
 Z_A(X)=\#\{0\le n\le X:r_A(n)=0\}.
```

All intervals count integers. An asymptotic basis of order two has finitely many holes. Erdős and Turán asked whether every such basis has unbounded representation counts (p. 215, question (2), <https://old.renyi.hu/~p_erdos/1944-02.pdf#page=5>). Erdős problem 28 remains open. We also leave open whether an arbitrary basis can have $`r_A(n)\le9`$ eventually. See <https://www.erdosproblems.com/28> and <https://github.com/1337isnot1337/solved-conjectures/issues/379>.

Suppose $`Z_A(X)=o(X)`$ and $`A`$ agrees with $`(P_1+Q_1)\cup(P_2+Q_2)`$ up to $`o(\sqrt X)`$ changes through $`X`$, where all four factors are infinite subsets of $`\mathbb N_0`$. Then

```math
 \liminf_{X\to\infty}\frac1X
 \sum_{\substack{0\le n\le X\\r_A(n)\ge10}} r_A(n)^2>0.
```

Section 4 gives the full list of mixtures covered by this argument. For repeated triples and four factors, Sections 1 and 2 give a first moment bound at twelve or sixteen. Section 5 treats coordinate exchanges and rank two at individual digit splits. Sections 6 and 7 locate many targets with eight representations when holes and the square mass at ten are both small. The latter conclusion requires no prescribed decomposition. Section 8 explains the limitations on density and on the moment hypothesis.

For brevity put

```math
 H_k(A;X)=\sum_{\substack{0\le n\le X\\ r_A(n)\ge k}}r_A(n),
 \qquad T_k(A;X)=\sum_{\substack{0\le n\le X\\ r_A(n)\ge k}}r_A(n)^2 .
```

For a finite set, omitting $`X`$ means summing over **all** targets, even when the set is contained in $`[0,X]`$. In Section 1 we also use these unrestricted counts for finite sets of arbitrary integers. All sumsets are ordinary sets of distinct values. A repeated factor denotes a sum with repetitions allowed. Write $`2\cdot A=\{2a:a\in A\}`$ for dilation.

## 1. A positive proportion of ordered pairs in a sumset

Take $`h\ge1`$ slots in a sum. The slots of type $`i`$ take values in a common nonempty finite integer set $`F_i`$ and have multiplicity $`h_i\ge1`$. Distinct types may also have identical factors. Put

```math
 B=\sum_i h_iF_i,\qquad h=\sum_i h_i,\qquad
 M=\min_i |F_i|,\qquad K=\prod_i\binom{2h_i}{h_i},\qquad L=K-1.
```

**Theorem 1.** Fix the pattern of types. There are constants $`M_0,c>0`$ depending only on that pattern such that, whenever $`M\ge M_0`$ and $`C\subseteq B`$,

```math
 b^2+H_K(C)\ge cN^2,\qquad N=|C|,\quad b=|B\setminus C|. \tag{1}
```

In particular $`K=12`$ for $`R+R+S`$ with types of sizes two and one, and $`K=16`$ for four factors treated separately. Taking $`C=A\cap B`$ gives the same lower bound with the high pairs counted in $`A`$, since every representation in $`C`$ persists. Neither coverage nor a moment bound is needed.

**Proof.** Assume $`N>0`$, $`b\lt N/(4L)`$ and $`H_K(C)\lt N^2/4`$. The other cases follow from the choice of $`c`$ below. Remove the high pairs from $`C^2`$, then every remaining pair whose target belongs to $`(B\setminus C)+B`$. The second removal costs at most $`Lb(N+b)`$ pairs. More than $`N^2/3`$ ordered pairs remain. At any remaining target $`n`$, every representation from $`B^2`$ lies in $`C^2`$ and $`r_B(n)=r_C(n)\le L`$.

Each endpoint occurring at any such target has at most $`L^h`$ ordered descriptions by its slots. In fact, fix one partner and one description of that partner. Exchange just slot $`j`$ with a description of the endpoint. The new partner takes different values for different entries of slot $`j`$, so there are at most $`L`$ possible values there. Multiply the bounds for the slots. This counts all descriptions of the endpoint.

Choose one description for each member of $`C`$. For a remaining pair label its $`2h`$ entries by position, even if some values coincide. Selecting $`h_i`$ labels of each type gives a first endpoint, with its complement giving the second. All $`K`$ selections are valid. This complementary choice also underlies the Hilbert cube argument of Nešetřil and Serra, equation (3) at <https://iti.mff.cuni.cz/series/2008/409.pdf#page=5>. Here two distinct selections $`I,J`$ must give equal sums since there are at most $`L`$ possible first values. Fix such $`I,J`$ for at least $`N^2/(3K(K-1))`$ original pairs.

Order the positions of each type in each selection once and for all. There are at most $`NL^h`$ assignments of values on $`I`$, by the description bound. Fix one accounting for at least $`N/(3K(K-1)L^h)`$ of those pairs. The sum on $`J\setminus I`$ equals the fixed sum $`v`$ on $`I\setminus J`$. Write $`Q`$ for the sumset of the slots in $`J\setminus I`$ and $`P`$ for the sumset of the remaining slots of $`I^c`$. An empty sumset of slots means $`\{0\}`$. We have $`P+Q=B`$ and $`q=|Q|\ge M`$ since $`J\setminus I`$ is nonempty. The complementary endpoint lies in $`C_0=C\cap(v+P)`$. For each such endpoint occurring here there are at most $`L^h`$ assignments on $`I^c`$. Together with the fixed assignment on $`I`$ they recover the original ordered pair. Hence

```math
 m=|C_0|\ge\alpha N,\qquad
 \alpha=\frac1{3K(K-1)L^{2h}},\qquad C_0+Q\subseteq v+B.
```

Let $`k_d=\#\{x\in C_0:x+d\in C_0\}`$ and let $`p_s`$ count pairs in $`C_0\times Q`$ with sum $`s`$. Two applications of Cauchy–Schwarz give

```math
 \sum_{u,w\in Q} k_{u-w}=\sum_s p_s^2\ge\frac{m^2q^2}{|B|},
 \qquad
 \sum_{u,w\in Q} k_{u-w}^2\ge\frac{m^4q^2}{|B|^2}.
```

Since $`k_{-d}=k_d`$, the last sum counts pairs $`(x,y)\in C_0^2`$ with choices of $`u,w`$ for which $`x+d,y-d\in C_0`$, where $`d=u-w`$. A pair with $`r_C(x+y)\lt K`$ admits at most $`L`$ shifts, as $`x+d`$ determines $`d`$, with at most $`q`$ choices of $`u,w`$ per shift. Each high pair costs at most $`q^2`$. It follows that

```math
 H_K(C)\ge\frac{m^4}{|B|^2}-\frac{Lm^2}{q}
 \ge m^2\left(\frac{\alpha^2}{4}-\frac Lq\right).
```

Thus $`M_0\ge8L/\alpha^2`$ and $`c=\min\{1/(16L^2),1/4,\alpha^4/8\}`$ suffice.

**Sharpness for (1).** Take the $`F_i`$ to be arbitrarily large sets of powers of a common integer base exceeding $`2h`$, with disjoint exponent sets across types. No carries occur. A target determines the combined multiset of entries of each type. The first endpoint chooses half of each multiset, giving at most $`K`$ ordered representations. Equality holds when the entries of each type are distinct. For $`C=B`$ this rules out $`K+1`$ in (1). These sets have no coverage requirement. The example gives no optimal threshold for bases.

### A bound with an ambient energy hypothesis

For either of the patterns giving twelve or sixteen, let $`A\subseteq[0,X]`$, $`X\ge1`$, $`M\ge2`$ and $`\sum_n r_A(n)^2\le C_1 X`$. Put $`b=|B\setminus A|`$. For $`k=10`$ or $`k=K`$ we have

```math
 \frac{|A\cap B|^2}{X}\ll_{C_1}
 (M-1)^{-1/2}+X^{-1/2}
 +\sqrt{\frac b{\sqrt X}}+\frac{T_k(A)}X. \tag{2}
```

Indeed $`|A|^2=\sum_n r_A(n)=O_{C_1}(X)`$ by Cauchy–Schwarz, so assume $`b\le\sqrt X`$. For any split $`B=P+Q`$ into nonempty groups of slots, fix $`u_0\in Q`$. Each $`u-u_0`$ for $`u\in Q\setminus\{u_0\}`$ occurs at least $`(|P|-2b)_+`$ times in $`A-A`$ by using a common member of $`P`$. Here $`x_+=\max(x,0)`$. The sum of squared difference multiplicities equals the sum of squared representation counts, by writing $`a-c=c'-b'`$ as $`a+b'=c+c'`$. Hence

```math
 |P|\le 2b+\sqrt{C_1 X/(M-1)}.
```

Discard pairs in $`(A\cap B)^2`$ on targets in $`(B\setminus A)+B`$ or with $`r_A\ge k`$. They number at most $`\sqrt{C_1 Xb|B|}+T_k(A)/k`$. For the rest the same collision $`I,J`$ as above exists, with at most $`k-1`$ partner values. For each fixed collision there are at most $`|A|(k-1)^h`$ assignments on $`I`$. For each assignment the complementary endpoint has at most $`1+2b+\sqrt{C_1 X/(M-1)}`$ possible values by the partial sumset bound, allowing an empty group. Each has at most $`(k-1)^h`$ descriptions. Summing over collisions and dividing by $`X`$ proves (2), using $`|B|\le|A|+b`$ and $`b/\sqrt X\le\sqrt{b/\sqrt X}`$. Both energy and tail here run over all sums of $`A`$.

## 2. A first moment bound for unions of repeated triples and four factors

Let $`U`$ be a fixed union of $`s\ge1`$ components, each $`R+R+S`$ or a sum of four sets. All factors are infinite subsets of $`\mathbb N_0`$. A longer sum can first be grouped into four nonempty groups. Assume

```math
 |(A\triangle U)\cap[0,X]|=o(\sqrt X),\qquad Z_A(X)=o(X). \tag{3}
```

**Theorem 2.** Take $`k=12`$, or $`k=16`$ if every component is a four-factor sum. Then

```math
 \liminf_{X\to\infty} H_k(A;X)/X>0. \tag{4}
```

If in addition $`\sum_{n\le X}r_A(n)^2=O(X)`$, the targets with $`r_A(n)\ge k`$ have positive lower natural density.

**Proof.** Set $`Y=\lfloor X/8\rfloor`$. Truncate **each factor** at $`Y`$ and keep the entire resulting sumset of each component. The union agrees with $`U`$ through $`Y`$ by nonnegativity, and lies in $`[0,4Y]`$. Coverage gives $`|A\cap[0,Y]|^2\ge Y+1-Z_A(Y)`$. By (3) some truncated component $`B`$ therefore satisfies

```math
 N=|A\cap B|\ge (1-o(1))\sqrt Y/s,\qquad
 |B\setminus A|=o(\sqrt Y).
```

The minimum truncated factor size tends to infinity for the fixed list. Apply (1) to $`A\cap B`$. Its high pairs remain high in $`A`$, with sums at most $`8Y\le X`$. This proves (4) for every sufficiently large scale. Finally $`H_k(A;X)^2`$ is at most the number of high targets through $`X`$ times $`\sum_{n\le X}r_A(n)^2`$, proving the density assertion.

## 3. A strict bound for sparse sets of differences

Let the set $`A\subseteq\mathbb N_0`$ vary along a sequence with $`t\downarrow0`$. Write $`r=r_A`$ and put

```math
 z_a=e^{-ta},\quad N=\sum_{a\in A}z_a,\quad s=tN^2,\quad
 w_d=\sum_{\substack{a,c\in A\\a-c=d}}e^{-t(a+c)/2},\qquad
 E=t\sum_{n\ge0}r(n)^2e^{-tn}=t\sum_{d\in\mathbb Z}w_d^2.
```

Here $`w_0=N`$. For any set $`D`$ of signed differences we have

```math
 \sum_{d\in D} w_d^2
 =\sum_{a,b\in A}z_a z_b
 \#\{c\in A:a+b-c\in A,\ a-c\in D\}. \tag{5}
```

In the square write $`a-c=c'-b=d`$. The common sum is $`a+b=c+c'`$ and the product of weights is $`z_a z_b`$. This also proves the energy identity. Each ordered pair $`(a,b)`$ counts distinct values of $`c`$, independently of how they were obtained.

**Lemma 3.** Assume

```math
 t\sum_{r(n)=0}e^{-tn}=o(1),\qquad
 t\sum_{r(n)\ge10}r(n)^2e^{-tn/4}=o(1), \tag{6}
```

with sums over nonnegative targets. For every varying $`D\subseteq\mathbb Z\setminus\{0\}`$ with $`t|D|\to0`$,

```math
 \limsup\frac1{N^2}\sum_{d\in D} w_d^2\lt1. \tag{7}
```

The gap can be chosen absolutely. The set of differences may depend on $`A`$ and $`t`$.

**Proof.** The first moment with weight $`e^{-tn/4}`$ is $`O(1/t)`$, by separating $`r\le9`$ from the tail. Thus $`\sum_{a\in A}e^{-ta/4}=O(t^{-1/2})`$. An odd count requires a diagonal representation, so the normalized weight of those targets is at most $`t\sum_a e^{-2ta}=o(1)`$. The second hypothesis pays for the whole high tail, including its odd counts. Outside these exceptions and holes the possible levels are $`2,4,6,8`$, where $`r^2\le10r-16`$. Since $`t\sum_n r(n)e^{-tn}=s`$,

```math
 2-o(1)\le s\le 8+o(1),\qquad E\le10s-16+o(1).
```

Suppose the ratio in (7) is at least $`1-o(1)`$ along a subsequence and $`s\to S`$. The measures

```math
 \nu_t=\sqrt t\sum_{a\in A}e^{-ta/2}\delta_{ta}
```

have bounded mass and tails $`O(e^{-L/4})`$ above $`L`$ by the estimate at $`t/4`$. Pass to a weak limit $`\nu`$ on the nonnegative half-line. Write $`\check\nu`$ for reflection about zero. On each interval $`[td,t(d+1))`$ define

```math
 f_t(x)=r(d)e^{-td/2},\qquad
 g_t(x)=w_d\,{\bf1}_{d\notin D\cup\{0\}},
```

using $`r(d)=0`$ for negative $`d`$. Both squared norms in $`L^2(\mathbb R)`$ are at most $`E`$. Take weak limits $`f,g`$ there along a further subsequence. These are densities of $`\nu*\nu`$ and $`\nu*\check\nu`$. Indeed the convolutions for $`\nu_t`$ converge weakly by bounded mass and tightness. Spreading each atom over its cell changes a compactly supported continuous test integral by at most a uniform mass bound times the modulus of continuity at $`t`$. Deleting the indicated difference cells costs at most $`\sqrt{t(1+|D|)E}=o(1)`$ in mass by Cauchy–Schwarz. The same test functions identify the weak $`L^2`$ limits.

Plancherel gives $`\|f\|_2=\|g\|_2`$ since both transforms have modulus $`|\widehat\nu|^2`$. Testing the sum measure against $`e^{-x/2}`$ on the half-line gives $`S`$ and that test has norm one there. Deleting zero costs $`s`$ in squared norm and deleting $`D`$ costs at least $`s-o(1)`$. Hence

```math
 S^2\le\|f\|_2^2=\|g\|_2^2
 \le\liminf\|g_t\|_2^2\le\limsup\|g_t\|_2^2
 \le 8S-16=S^2-(S-4)^2 .
```

Equality forces $`S=4`$, strong $`L^2`$ convergence of $`g_t`$ to $`g`$ and $`f(x)=S e^{-x/2}{\bf1}_{x>0}`$ almost everywhere. The Laplace transform of $`\nu`$ is the positive square root of $`S/(u+1/2)`$ at $`u\ge0`$. Uniqueness and the gamma integral give

```math
 d\nu(x)=\sqrt{S/\pi}\,x^{-1/2}e^{-x/2}{\bf1}_{x>0}\,dx .
```

We now use C. M. Hong's comparison of individual weights at two scales and the resulting contradiction in the tail of a gamma difference density. See *Signed sums and the square mean of additive bases*, Theorem 4, especially step 3 and equation (3), <https://hexagonmath.org/pdf/2612.07887v1#page=5>. At order two the block factor is one. With Hong's scale $`X=2/t`$, passing to $`X/2`$ squares each weight. Here saturation after sparse deletion has fixed the mass parameter at four. We need the following inequality on the remaining cells,

```math
 w_d^2\ge \sum_{a-c=d}e^{-t(a+c)}. \tag{8}
```

It retains the diagonal term of the square for every actual ordered pair. Spread the right side as a step function on the same cells, deleting the same cells as for $`g_t`$. Its values are at most $`w_d`$, so the mass removed is again negligible. Its measures converge weakly to $`\mu*\check\mu`$ for $`d\mu(x)=e^{-x/2}d\nu(x)`$. On the left $`g_t^2\to g^2`$ in $`L^1`$. Testing (8) against nonnegative continuous functions of compact support gives $`g^2\ge h`$ almost everywhere, where $`h`$ is the density of $`\mu*\check\mu`$. For $`x>0`$,

```math
 \begin{aligned}
 g(x)&=\frac S\pi e^{-x/2}
       \int_0^\infty\frac{e^{-u}}{\sqrt{u(u+x)}}\,du
       \le \frac S{\sqrt{\pi x}} e^{-x/2},
 \\ h(x)&=\frac S\pi e^{-x}
       \int_0^\infty\frac{e^{-2u}}{\sqrt{u(u+x)}}\,du
       \ge \frac{2Se^{-2}}{\pi\sqrt{x+1}}e^{-x}.
 \end{aligned}
```

The lower estimate uses $`0\lt u\lt1`$. This yields $`h(x)>g(x)^2`$ on a whole ray, a contradiction. If no absolute gap held for sufficiently small $`t`$, both errors in (6) and $`t|D|`$, one could choose all four quantities at most $`1/j`$ with ratio at least $`1-1/j`$ successively. This would contradict the argument just given.

## 4. Mixtures of sumsets

**Theorem 4.** Fix a finite list with $`k`$ sums $`P+Q`$, $`\ell`$ doubles $`R+R`$, and $`j`$ triples $`U+V+W`$, where

```math
 \frac k2+\frac{\ell}4+\frac j6\le1. \tag{9}
```

One may adjoin any fixed finite number of sums $`R+R+S`$ and four-factor sums. Use any of the indicated descriptions for each component. Overlaps, equal factors and nonunique representations are allowed. Let $`B`$ denote the union.

* For finite integer factors there are $`M_*,\delta>0`$ depending only on the fixed list such that if all factors have size at least $`M_*`$, then for all sufficiently large $`X`$ and every $`A\subseteq[0,X]`$,

```math
 \frac{|A\triangle B|}{\sqrt X}
 +\frac{Z_A(X/4)+T_{10}(A)}{X}\ge\delta. \tag{10}
```

The symmetric difference counts all integers, without any location restriction on the finite factors. The tail includes every sum through $`2X`$. The proof works with coverage through any fixed positive fraction of $`X`$ up to one, with constants allowed to depend on that fraction. In particular one can use $`X/2`$ for two ordinary sums.

* For infinite nonnegative integer factors, assume (3) with $`U=B`$. Then

```math
 \liminf_{X\to\infty} T_{10}(A;X)/X>0. \tag{11}
```

This gives infinitely many targets with at least ten ordered representations, and positive lower natural density of such targets if the counts are eventually bounded. The lower bound on square mass passes to supersets. For two ordinary sums, four doubles or six triples the equality in (9) makes strictness in Lemma 3 essential.

**Proof of (10).** Failure gives a sequence with $`X\to\infty`$, all factor sizes tending to infinity and both terms tending to zero. Since the low levels are supported in $`[0,2X]`$, the total energy is $`O(X)`$. Cauchy–Schwarz and coverage give $`|A|\asymp\sqrt X`$, so $`|B|=O(\sqrt X)`$.

Each adjoined component $`B_i`$ has $`|B_i\setminus A|=o(\sqrt X)`$ and $`H_K(A\cap B_i)\le T_{10}(A)/10=o(X)`$ for its threshold $`K`$. By (1) its intersection with $`A`$ has size $`o(\sqrt X)`$. Dropping these finitely many components changes the symmetric difference by at most $`o(\sqrt X)`$, even with overlaps. The empty remaining union is impossible by coverage. Write $`B`$ again for the remaining union.

Assign each $`a\in A\cap B`$ to one component containing it and choose one tuple there. In each component with $`h=2`$ or $`3`$ slots write $`P_I`$ for the partial sumset on slots $`I`$, with $`P_\varnothing=\{0\}`$. Every nonempty proper partial sumset has size $`o(\sqrt X)`$. In fact its complementary sumset grows, so the difference count in the proof of (2) bounds its size by

```math
 2|B\setminus A|+\sqrt{\frac{\sum_n r_A(n)^2}{|P_{I^c}|-1}}.
```

Let $`D`$ be the union of the nonzero differences within all these nonempty proper partial sumsets. Then $`|D|=o(X)`$.

Discard ordered pairs from $`A^2`$ with sum in $`(B\setminus A)+B`$ or with $`r_A\ge10`$. The former targets number $`o(X)`$ and support $`o(X)`$ pairs by Cauchy–Schwarz. The latter pairs number at most $`T_{10}(A)/10=o(X)`$. At every surviving target, all representations in $`B^2`$ lie in $`A^2`$ and number at most nine. Each value occurring with any partner from its component at a surviving target has at most $`9^h`$ tuple descriptions there by the one-slot exchange in Section 1.

Consider a surviving pair $`a,b`$ assigned to the same ordinary or triple component. For a subset $`I`$ of slots, let $`c_I`$ take the entries of $`b`$ on $`I`$ and of $`a`$ elsewhere. Since $`c_I+c_{I^c}=a+b`$, both lie in $`A`$. We show that the $`2^h`$ values are distinct except on $`o(X)`$ original pairs. Fix $`I\ne J`$ and put $`T=I\triangle J`$. If $`c_I=c_J`$, then the displayed tuples of $`c_I,c_{I^c}`$ have equal partial sums on $`T`$, since passing to $`J`$ exchanges just those slots. There are $`O(\sqrt X)`$ choices of $`c_I`$ and boundedly many descriptions for each. After one is fixed, $`c_{I^c}`$ belongs to a translate of $`P_{T^c}`$, of size $`o(\sqrt X)`$ even when $`T`$ is full. There are again boundedly many descriptions. Reversing the exchange recovers $`a,b`$. Summing over the fixed number of choices of $`I,J`$ proves the exception bound. Each nonempty proper exchange now supplies a distinct $`c`$ in (5), since $`a-c_I`$ is a nonzero difference within $`P_I`$.

For a double write $`a=p+q`$, $`b=u+v`$ with entries in $`R`$. A repetition within one summand costs at most $`|R||A|`$ pairs per side. Equality across summands costs at most $`|R||A|`$ per positional choice, since after fixing $`a`$ only the other entry of $`b`$ remains free. These costs are $`o(X)`$. With distinct entries the four mixed sums $`p+u,p+v,q+u,q+v`$ differ from $`a`$ by nonzero differences of $`R`$. Two sharing an entry are distinct. Equal complementary values force a target in $`2\cdot A`$, accounting for $`O(X^{3/4})`$ ordered pairs by Cauchy–Schwarz and the energy bound. Outside these exceptions we obtain four choices in (5).

Choose $`t=J/X`$ last, with $`J\to\infty`$ sufficiently slowly and $`J=o(X)`$. All the finitely many exceptional counts, the holes, the tail and $`|D|`$ can be made $`o(X/J)`$, and $`|A\setminus B|=o(\sqrt{X/J})`$. This follows by keeping $`J`$ fixed until all the required ratios are sufficiently small and then increasing it by one. The normalized geometric mass beyond $`X/4`$ is $`O(e^{-J/4})`$. Thus (6) holds and $`N^2\asymp X/J`$. Write $`N_i`$ for the weight $`\sum z_a`$ in class $`i`$ and $`b_i=2,4,6`$ for an ordinary sum, double or triple respectively. Since the weights are at most one, (5) gives

```math
 \sum_{d\in D}w_d^2
 \ge\sum_i b_iN_i^2-o(N^2)
 \ge\frac{(\sum_i N_i)^2}{\sum_i 1/b_i}-o(N^2)
 \ge(1-o(1))N^2 .
```

Here $`\sum_i N_i=N-o(N)`$ and (9) bounds the positive denominator. This contradicts (7). A different fixed coverage fraction only changes the geometric remainder.

**Passage to (11).** For a large endpoint $`T`$ put $`Y=\lfloor T/8\rfloor`$. Group any longer sums into four slots before truncating each factor at $`Y`$. Keep every sum in the resulting union $`B'`$ and put

```math
 A'=(A\cap B')\cup(A\cap[0,Y]).
```

Then $`A'\subseteq[0,4Y]`$. The union $`B'`$ agrees with $`B`$ through $`Y`$ and is contained in $`B\cap[0,4Y]`$. Thus $`|A'\triangle B'|=o(\sqrt Y)`$ and coverage through $`Y`$ is unchanged. Every factor size eventually exceeds $`M_*`$. Apply (10) at $`X=4Y`$ and use $`T_{10}(A')\le T_{10}(A;T)`$ because $`8Y\le T`$. This proves (11) with a lower bound depending only on the list. The onset can depend on the basis and its approximation. An eventual bound $`B_0`$ on counts converts square mass into a target count by division by $`B_0^2`$ after removing a finite initial segment.

## 5. Coordinates and individual digit splits

### Two classes with interchangeable coordinates

Under (6), suppose all but $`o(N)`$ weight of $`A`$ can be partitioned into at most two classes. Pass to a subsequence on which the weight fractions converge and discard classes of vanishing fraction. In each retained class give each $`a`$ a description $`a=p(a)+q(a)`$ by integers. For the law on that class proportional to $`z_a`$, the following two properties cannot hold together in every retained class.

1. Both coordinate distributions have largest atom $`o(1)`$.
2. For independent $`a,b`$ from the class, both $`p(a)+q(b)`$ and $`p(b)+q(a)`$ belong to $`A`$ with probability $`1-o(1)`$.

To prove this, condition first on $`a\le L/t`$ for large fixed $`L`$. The relative loss is $`O(e^{-L/2})`$ by the bound on $`\sum_a e^{-ta/2}`$ and the positive limiting weight fraction. Draw $`k>e^{6L}`$ members $`b_j`$ independently from the restricted law. For fixed $`L,k`$, the probability of any collision of their second coordinates is at most $`\binom k2`$ times the largest restricted atom. The expected mass of members failing one of the exchanges is at most $`k`$ times the restricted failure probability. Both tend to zero. By Markov's inequality and a diagonal choice of successively larger fixed $`L,k`$, we can take $`L\to\infty`$ slowly and find a sample with distinct second coordinates losing only $`o(1)`$ of the class probability. Keep those members passing every exchange.

For each surviving first coordinate $`p`$ all $`p+q(b_j)`$ belong to $`A\cap[0,2L/t]`$, since the two exchanged outputs are nonnegative and sum to at most $`2L/t`$. If there are $`R`$ such first coordinates, the $`k-1`$ distinct nonzero differences $`q(b_j)-q(b_1)`$ each have weight at least $`Re^{-2L}`$. Thus

```math
 (k-1)R^2e^{-4L}\le E/t=O(N^2),
```

giving $`R=o(N)`$. Repeat with the coordinates interchanged and intersect the surviving subsets. This loses only $`o(N)`$ weight. Both coordinate supports in each remaining class now have size $`o(N)`$ and the two probabilistic properties persist under restriction.

Let $`D`$ collect all nonzero differences internal to these supports. Then $`t|D|=o(1)`$. Diagonal targets carry negligible pair weight since

```math
 \sum_{n\in2\cdot A} r(n)e^{-tn}
 \le (E/t)^{1/2}\left(\sum_{a\in A} e^{-2ta}\right)^{1/2}
 =O(N^{3/2}).
```

For all but $`o(N^2)`$ weight of same-class pairs both coordinates differ, the exchanges succeed and the two outputs are distinct. Each output is a choice in (5), since the difference from the first member is the difference of the exchanged coordinates. The right side is at least $`2\sum_i N_i^2-o(N^2)\ge(1-o(1))N^2`$ for the remaining class weights $`N_i`$, contradicting (7).

A related consequence applies to every two-coloring in an eventual-cap-nine basis. For any $`D`$ as in Lemma 3, a positive fraction of **all** independent pairs under the law $`z_a/N`$ are monochromatic and have no alternative unordered representation of their sum with both new endpoints $`c,c'`$ satisfying $`a-c,a-c'\in D`$. Indeed (6) holds, monochromatic pairs have probability at least one half, and every such alternative with distinct endpoints contributes twice in (5). The diagonal targets cost $`o(1)`$ in probability. The absolute gap in (7) gives the assertion.

### Rank two at an interior digit split

For $`A\subseteq[0,X]`$ and integer radix $`m`$ write

```math
 B_{uv}={\bf1}_{u+mv\in A},\qquad
 0\le u\lt m,\quad 0\le v\le\lfloor X/m\rfloor.
```

**Theorem 5.** There is an absolute $`\delta'>0`$ such that whenever $`m`$ and $`X/m`$ are both sufficiently large,

```math
 \frac{\inf_{\mathop{\mathrm{rank}} C\le2}\|B-C\|_F^2}{\sqrt X}
 +\frac{Z_A(X/2)+T_{10}(A)}{X}\ge\delta'. \tag{12}
```

Here $`C`$ may be complex and $`\|\cdot\|_F`$ is the Frobenius norm. Consequently every such split of every sufficiently long prefix of an eventual-cap-nine basis loses an absolute positive fraction of squared norm to rank-two approximation. The prefix threshold may depend on the basis.

**Proof.** Otherwise take a sequence on which both dimensions grow and the left side tends to zero. As in Section 4, total energy is $`O(X)`$ and $`|A|\asymp\sqrt X`$. A row or column support, regarded as a subset $`U`$ of $`A`$, has at most $`2\lfloor X/m\rfloor+1`$ or $`2m-1`$ possible pair sums respectively. Since $`|U|^4\le |U+U|\sum_n r_A(n)^2`$, the maximum occupancy is $`o(\sqrt X)`$.

Choose $`t=J/X`$ as in Section 4 with $`J\to\infty`$ slowly enough that (6) holds, $`t(m+X/m)=o(1)`$, the maximum occupancy is $`o(N)`$ and a rank-two approximant has squared error $`o(N)`$. Form

```math
 M_{uv}=e^{-t(u+mv)/2}B_{uv},\qquad \|M\|_F^2=N.
```

The same diagonal row and column contractions applied to the approximant preserve the rank bound and cannot increase error. Projection onto its column space therefore captures at least $`(1-o(1))N`$ of the squared norm. This is at most the sum of the two largest squared singular values, by diagonalizing $`MM^*`$ and using that the diagonal weights of a rank-two orthogonal projection lie in $`[0,1]`$ and sum to at most two. Consequently

```math
 \|MM^*\|_F^2=\|M^*M\|_F^2=\sum_i\sigma_i(M)^4
 \ge(1/2-o(1))N^2.
```

Each Gram diagonal costs $`o(N^2)`$ in squared norm by the maximum occupancy bound and trace $`N`$. Off the diagonal, $`MM^*`$ sums weights for a common high coordinate and difference $`u-u'`$ of magnitude below $`m`$. The other Gram uses a common low coordinate and nonzero differences $`m(v-v')`$. These difference families are disjoint. At a given difference the entries use disjoint ordered pairs with nonnegative weights, so the sum of their squares is at most $`w_d^2`$. Their combined support $`D`$ has size $`O(m+X/m)`$. This gives $`\sum_{d\in D}w_d^2\ge(1-o(1))N^2`$, contrary to (7).

The same comparison gives $`\limsup\sum_i(\sigma_i(M)^2/N)^2\lt1/2`$ under (6) whenever the largest weighted row and column squared norms are $`o(N)`$ and $`t(m+X/m)=o(1)`$. For the basis consequence of (12), the prefix tail over all sums is bounded by the finite initial tail of the basis and the holes are bounded. Also $`\|B\|_F^2=|A|=O(\sqrt X)`$ with an absolute constant eventually, by counting sums through $`2X`$.

## 6. A single prefix and prescribed cross differences

For this section and the next, $`D`$ is a set of **positive** differences. At target $`n`$ make each unordered representation with unequal summands a vertex. For two distinct vertices with smaller summands $`a\lt c\lt n/2`$ the two positive cross differences are $`c-a`$ and $`n-a-c`$. Let $`e_i(n)`$ count unordered pairs of distinct vertices having exactly $`i`$ of those differences in $`D`$. Write

```math
 \lambda=\frac{1387}{1701},\qquad
 H_{D,A}(n)={\bf1}_{r_A(n)\ge8}
 \left[(r_A(n)-2)(r_A(n)-6)-8e_2(n)-4\lambda e_1(n)\right]_+ .
```

The symbol $`H_{D,A}(n)`$ denotes this local quantity only. For $`A\subseteq[0,X]`$ put $`B=A\cap[0,X/2]`$ and $`P_D=\#\{(a,c)\in B^2:|a-c|\in D\}`$.

**Theorem 6.** For each fixed $`C>0`$ there is $`\epsilon(C)>0`$ such that for all sufficiently large $`X`$, all these sets $`A`$ with $`\sum_{n\le X}r_A(n)\le CX`$ and every $`D`$,

```math
 P_D+ Z_A(X)+\sum_{0\le n\le X}H_{D,A}(n)\ge\epsilon(C)X. \tag{13}
```

Under $`\sum_{n\le X}r_A(n)^2\le CX`$ one can replace $`P_D`$ by $`|D|`$ after changing the constant. Indeed the first moment is then bounded and all sums of $`B`$ are through $`X`$. Cauchy–Schwarz on the difference multiplicities of $`B`$ gives $`P_D^2\le2|D|CX`$. In particular a basis with bounded upper mean square has $`\sum_{n\le X} H_{D,A}(n)\gg_C X`$ for every sufficiently large $`X`$ and all $`|D|\le c(C)X`$ for sufficiently small $`c(C)>0`$. One set $`D`$ may be chosen after seeing the prefix, for use on that entire prefix.

**Consequence at eight.** There is an absolute $`c>0`$ such that for every sufficiently large $`X`$, every $`A\subseteq[0,X]`$ and every $`|D|\le cX`$, at least one of the following holds.

1. $`Z_A(X)\ge cX`$.
2. $`T_{10}(A;X)\ge cX`$.
3. At least $`cX`$ targets through $`X`$ have $`r_A(n)=8`$ and satisfy

```math
 (e_2=0,\ e_1\le3)\qquad\text{or}\qquad(e_2=1,\ e_1\le1). \tag{14}
```

Indeed if all three ratios and $`|D|/X`$ tend to zero along a sequence, the prefix energy is at most $`83X`$ eventually. Then $`|B|^2\le\sum_{n\le X}r_A(n)=O(X)`$, so there are only $`O(\sqrt X)`$ targets at level nine, each contributing at most 21. At eight the positive part is nonzero exactly in (14) and is at most 12. The higher levels cost at most their square mass. This contradicts the cardinality version of (13).

Thus (14) holds on a positive proportion of targets along any subsequence with vanishing hole and ten-tail square-mass ratios. In particular it holds on every sufficiently large prefix of an eventual-cap-nine basis, with onset depending on the basis. At eight there are four vertices and at least three of their six pairs avoid $`D`$ in both differences. The targets may depend on $`D`$ and $`X`$. For such a basis we may include all differences up to $`c'X`$ and all positive differences with at least $`L`$ occurrences among members through $`X`$. Choose $`c'`$ small and $`L`$ large, both absolute, using $`|A\cap[0,X]|^2\le\sum_{n\le2X}r_A(n)=O(X)`$ eventually. A single energy bound through $`X`$ controls that argument for the lower-half members only.

## 7. Proof of Theorem 6

Jana Hesse proved the infinitely-often bound at eight and supplied the two derivative tests and the ratio $`1849/1701`$ used here. See Theorem 1.1, Section 4.1, equation (4.4) and Section 7 of <https://github.com/azxer-gif/erdos-turan-lower-bound-8/blob/17cf026ab0fbc9e91d472743cad5284777e017f6/erdos-turan-lower-bound-8-v0.1.0.pdf>. The earlier finite-prefix argument by OpenAI Codex and Cinna Davis at <https://github.com/1337isnot1337/solved-conjectures/blob/8719546c2329d682717d0e9bc0e274c0bda7f4ee/research/erdos-turan-additive-basis/ENERGY.md> uses the symmetrized tests. We project away the selected differences first and keep track of the two cross differences before symmetrization. We give the details because the first moment hypothesis permits large fourth moments at smaller scales.

### Unselected quadruples and the scale interval

Suppose (13) fails along a sequence with all three terms $`o(X)`$. For a set $`T`$ let $`W_T(n)`$ count quadruples $`a+b=c+c'=n`$ from $`T^4`$ with $`|a-c|\notin D`$. A pair of distinct vertices gives eight ordered quadruples, with two orders of the vertices and two choices of orientation for each vertex. Each absolute cross difference occurs four times. Therefore, writing $`r=r_A`$ and $`H=H_{D,A}`$,

```math
 0\le W_B(n)\le W_A(n)\le r^2-8e_2-4e_1\le8r+H. \tag{15}
```

For $`r\lt8`$ use $`r^2\le8r`$. At higher levels use $`\lambda\le1`$ and the definition of $`H`$. All sums from $`B`$ are through $`X`$, so $`\sum_n W_B(n)=O_C(X)`$. On targets through $`X/2`$ the representations from $`A`$ and $`B`$ coincide.

Choose $`J\to\infty`$ slowly with $`\rho=J^3/X\to0`$ and $`J^3`$ times each of the three error ratios tending to zero. For now let $`J/(2X)\le t\le J^2/X`$. On the circle with probability measure $`d\sigma=d\theta/(2\pi)`$ put

```math
 F_j=t^{1/4}\sum_{a\in B}(ta)^j e^{-ta/2+\mathrm i a\theta},
 \qquad m=m(t)=\sqrt t\sum_{a\in B}e^{-ta}.
```

Use $`0^0=1`$. Let $`Q`$ be the Fourier projection retaining precisely the frequencies outside $`D\cup(-D)`$, including zero. Put $`Y=Q(|F_0|^2)`$ and $`R=(1-Q)(|F_0|^2)`$. By Parseval and (15),

```math
 \|Y\|_2^2=t\sum_n W_B(n)e^{-tn}\le8m^2+o(1),
 \qquad \|R\|_\infty\le\sqrt t P_D. \tag{16}
```

Indeed the square of a coefficient uses $`a-c=c'-b`$ and weight $`te^{-t(a+b)}`$. Above $`X/2`$ the unselected sum costs $`O_C(J^2 e^{-J/4})`$. Below that boundary the contribution of $`H`$ is at most $`(J^2/X)\sum_{n\le X}H(n)=o(1)`$ and $`t\sum_n r_B(n)e^{-tn}=m^2`$. The supremum estimate follows by summing the omitted terms.

### A lower bound on the central arc

Fix $`0\lt\eta\lt1`$ and choose a smooth real function $`\psi`$ equal to $`e^{-x/2}`$ for $`x\ge0`$, zero for $`x\le-\eta`$ and bounded in magnitude by two in between. Use

```math
 K_t(\theta)=\sqrt t\sum_{j\in\mathbb Z}\psi(tj)e^{\mathrm i j\theta}.
```

The nonnegative coefficients give $`\int F_0^2\overline{K_t}\,d\sigma=m^2`$. Riemann sums give $`\|K_t\|_2^2\le1+4\eta+o(1)`$. The sum of absolute second differences of $`\psi(tj)`$ is at most $`t\|\psi''\|_1`$ by writing each difference as a double integral over a square of side $`t`$ and summing the adjacent intervals in one variable. Thus the direct bound and summation by parts twice give

```math
 |K_t(\theta)|\ll_\eta t^{-1/2}\min(1,t^2/|\theta|^2)
 \qquad(-\pi\le\theta\le\pi).
```

In particular $`\|K_t\|_1=O_\eta(\sqrt t)`$ and its squared norm on $`|\theta|>\rho`$ is $`O_\eta((t/\rho)^3)`$. Since $`|F_0^2|\le |Y|+|R|`$, (16) yields

```math
 m^2\le (1+4\eta+o(1))^{1/2}(8m^2+o(1))^{1/2}
       +O_\eta(tP_D).
```

Taking one fixed $`\eta`$ bounds $`m`$ and $`\|Y\|_2`$ uniformly on the enlarged interval. For each fixed $`\eta`$ the same split now bounds the pairing on $`|\theta|>\rho`$ by $`o(1)`$, since $`t/\rho\le1/J`$ and $`tP_D=o(1)`$. Choose a smooth cutoff $`0\le\chi\le1`$ equal to one on $`|\theta|\le\rho`$ and zero outside $`|\theta|\le2\rho`$, with $`|\chi'|\ll1/\rho`$. Cauchy–Schwarz on the central arc gives $`m^4\le(1+4\eta+o(1))\int\chi |F_0|^4\,d\sigma+o(1)`$. Sending $`\eta`$ down to zero after the sequence limit, with the original uniform bound on $`m`$, yields

```math
 \int\chi |F_0|^4\,d\sigma\ge m^4-o(1). \tag{17}
```

Restrict now to $`J/X\le t\le J^2/X`$. Write $`\langle\cdot\rangle`$ for averaging in $`dt/(t\log J)`$ on this interval. For fixed $`i,j`$,

```math
 \|Q(F_i\overline{F_j})\|_2^2
 \le t\sum_n W_B(n)(tn)^{2(i+j)}e^{-tn}=O_{i,j}(1).
```

All entries of a quadruple are at most $`n`$ and (16) at $`t/2`$ absorbs the polynomial. The omitted part is $`O_{i,j}(\sqrt t P_D)`$ in supremum norm by exponential decay, so its $`L^2`$ norm on $`|\theta|\le2\rho`$ is $`O_{i,j}(\sqrt{\rho t}P_D)=o(1)`$. Taking $`i=j`$ gives bounded local fourth moments of every fixed $`F_i`$, including at both scale endpoints. These bounds justify replacing projected products by full products in local squared integrals, with error $`o(1)`$.

### Hesse's rows and the two cross differences

In these variables the two polynomials are

```math
 \begin{aligned}
 G(x,y)&=31+9(x+y)-2(x+y)^2-8xy+4xy(x+y),
 \\ G'(x,y)&=(y-x)(11-2(x+y)+4xy).
 \end{aligned}
```

The prime labels the second row. For $`U(x,y)=\sum u_{ij}x^iy^j`$ write $`Z_U=\sum u_{ij}F_i\overline{F_j}`$. The zero coefficient of $`QZ_G`$ is $`\sqrt t\sum_{a\in B}G(ta,ta)e^{-ta}`$, with $`G(x,x)=31+18x-16x^2+8x^3`$. The diagonal moments $`D_j=\sqrt t\sum_{a\in B}(ta)^j e^{-ta}`$ satisfy

```math
 t\partial_t D_j=(j+1/2)D_j-D_{j+1}.
```

They are bounded by a fixed multiple of $`m(t/2)`$. Integrating and dividing by $`\log J`$ therefore replaces $`D_1,D_2,D_3`$ in the average by $`1/2,3/4,15/8`$ times $`\langle m\rangle`$ respectively, up to $`o(1)`$. The resulting coefficient is $`31+9-12+15=43`$. The mean lost to $`\chi`$ is $`O(\sqrt\rho)`$ by the global projected norm. Cauchy–Schwarz for the weight $`1-\chi`$ now gives

```math
 \left\langle\int(1-\chi)\sum_{U=G,G'}|QZ_U|^2\,d\sigma\right\rangle
 \ge1849\langle m\rangle^2-o(1). \tag{18}
```

For the local part set

```math
 M_{ijkl}=\left\langle\int\chi F_i F_j\overline{F_k F_l}\,d\sigma\right\rangle,
 \qquad d=i+j+k+l.
```

Write $`A_1`$ for the sum of the two moments obtained by raising $`i`$ or $`j`$ by one, and $`A_2`$ for the analogous sum raising $`k`$ or $`l`$. The identities

```math
 t\partial_\theta F_i=\mathrm i F_{i+1},\qquad
 t\partial_tF_i=(i+1/4)F_i-F_{i+1}/2
```

give $`A_1-A_2=O(J^2/(X\rho))`$ by angular integration by parts, and $`(A_1+A_2)/2=(d+1)M_{ijkl}+O(1/\log J)`$ by integration in scale. The local fourth moments bound the first error on the support of $`\chi'`$ and the second at both endpoints. The cutoff is independent of $`t`$. Both raised sums are therefore $`(d+1)M_{ijkl}+o(1)`$.

Consequently linear identities among these moments up to $`o(1)`$ follow from exact identities on substituting

```math
 M_{ijkl}\longmapsto d!\,x^i(1-x)^j y^k(1-y)^l
```

and averaging under independent reflections of $`x`$ and $`y`$ about $`1/2`$. Indeed division by $`d!`$ turns the two recurrences into multiplication by $`x+(1-x)`$ or $`y+(1-y)`$. Raise all terms to common degrees in each variable. The resulting products of Bernstein basis polynomials are linearly independent, and the moments are symmetric within each of the two index pairs.

For the sum of the two squared rows the polynomial before reflection is

```math
 P(z)=\sum_{U=G,G'} U(zx,zy)\,U(z(1-y),z(1-x)),\qquad
 K(x,y)=\sum_{j=0}^6 j!\,[z^j]P(z).
```

The reversed order $`1-y,1-x`$ comes from conjugating the second row factor. To expand, put $`s=x+y`$, $`p=(x-y)^2`$, $`q=(s-1)^2`$, $`v=p-q`$. Then

```math
 \begin{aligned}
 A_s&=31+9sz+(2p-4s^2)z^2+s(s^2-p)z^3,
 \\ B_s&=11-2sz+(s^2-p)z^2,
 \\ P(z)&=A_s A_{2-s}+pz^2 B_s B_{2-s},
 \\ K(x,y)&=1701+v\big(118-1152(p+q)+720v^2\big).
 \end{aligned} \tag{19}
```

The last line follows by multiplication using $`s(2-s)=1-q`$. Either reflection interchanges $`p,q`$, so the average of $`K`$ is 1701. Applying the moment identity, the local replacement of projected rows and (17) gives

```math
 \left\langle\int\chi\sum_{U=G,G'}|QZ_U|^2\,d\sigma\right\rangle
 =1701\left\langle\int\chi|F_0|^4\,d\sigma\right\rangle+o(1)
 \ge1701\langle m^4\rangle-o(1). \tag{20}
```

We also need a lower bound **before** reflection. For $`x,y\in[0,1]`$, $`\sqrt p+\sqrt q\le1`$, giving $`2(p+q)\le1+v^2`$ by squaring $`2\sqrt{pq}\le1-p-q`$. For $`v\ge0`$, (19) implies $`K\ge1701-458v+144v^3\ge1387`$, since the cubic decreases on $`[0,1]`$. For $`v\lt0`$ the bracket is at most $`118`$ by $`p+q\ge|v|`$ and $`|v|\le1`$, giving $`K\ge1583`$.

### The global comparison

Parseval expresses the averaged full-circle squared norm of both projected rows as a sum over just the quadruples counted by $`W_B`$. For $`n>0`$ put $`x=a/n`$, $`y=c/n`$ in each quadruple. The term at scale $`t`$ is $`t e^{-tn}P(tn)`$ because the two coefficient pairs are $`(a,c)`$ and $`(c',b)`$. The target zero contributes $`O(J^2/X)`$.

In the average we may replace $`P(tn)`$ by $`K(x,y)`$ with total error $`o(1)`$. In detail, fix any bounded coefficient $`\gamma`$ on these quadruples, independent of $`t`$, and put

```math
 V_j(t)=t\sum_{\substack{a+b=c+c'=n>0\\a,b,c,c'\in B,\ |a-c|\notin D}}
 \gamma (tn)^j e^{-tn}.
```

By (16) at $`t/2`$, $`V_j`$ is bounded uniformly for fixed $`j`$. Since $`t\partial_tV_j=(j+1)V_j-V_{j+1}`$, averaging replaces $`V_{j+1}`$ by $`(j+1)V_j`$ up to $`O(1/\log J)`$. Apply this repeatedly for each coefficient $`\gamma=[z^j]P`$. This argument only requires bounds for the unselected counts.

The unselected kernel above $`X/2`$ costs $`o(1)`$ by boundedness of $`K`$ and the upper-half estimate in (16). Through $`X/2`$ we can use the representations of $`A`$. At a positive target the kernel sum over **all** quadruples is exactly $`1701r^2`$ by reflecting $`a`$ to $`n-a`$. If both differences of a vertex pair are selected, the eight removed terms are closed under that reflection and sum to $`8\cdot1701`$. If just one is selected, the four removed terms sum to at least $`4\cdot1387`$. Other removed terms have nonnegative kernel. Combining this upper bound with (18) and (20) gives, for $`\kappa=1849/1701`$,

```math
 \langle m^4\rangle+\kappa\langle m\rangle^2
 \le\left\langle t\sum_{0\le n\le X/2}
       (r^2-8e_2-4\lambda e_1)e^{-tn}\right\rangle+o(1). \tag{21}
```

Including zero changes the bound by $`o(1)`$. The pointwise estimate

```math
 r^2-8e_2-4\lambda e_1
 \le 8r-12+H+12{\bf1}_{r\in\{0,1,7\}}
```

follows from the definition for $`r\ge8`$ and inspection of the smaller levels. Holes and $`H`$ are negligible after normalization by the choice of $`J`$. The normalized probability of odd counts through $`X/2`$ is at most $`t\sum_{a\in B} e^{-2ta}\le\sqrt t\,m=o(1)`$. This estimate is used only for the exceptional indicator. The normalized total weight through $`X/2`$ is $`1+o(1)`$. Hence the right side of (21) is at most $`8\langle m^2\rangle-12+o(1)`$. Coverage and the same odd-count estimate give $`m^2\ge2-o(1)`$ uniformly.

Let $`S=\langle m^2\rangle`$. For two independent scales the values $`m,m'`$ satisfy $`(m+m')^2\ge8-o(1)`$. Multiplying by $`(m-m')^2`$ and averaging gives

```math
 \mathop{\mathrm{Var}}(m^2)\ge(8-o(1))\mathop{\mathrm{Var}}(m).
```

Thus the left side of (21) is at least $`S^2+\kappa S-o(1)`$. This is impossible since

```math
 S^2-(8-\kappa)S+12\ge12-\frac{(8-\kappa)^2}4
 =\frac{609167}{11573604}>0 .
```

This proves (13) and completes the single-prefix argument.

## 8. A binary example testing both qualifications

Use the complementary digit construction of Raikov and Stöhr, with a varying allocation of positions. See Melvyn B. Nathanson, *Cassels Bases*, Theorem 2, <https://www.theoryofnumbers.com/melnathanson/pdfs/nath2010-138.pdf#page=4>. Partition the binary places from the least significant upward into consecutive runs of lengths $`1,1,2,2,3,3,\ldots`$. Assign the first run of each length to $`U`$ and the second to $`V`$, allowing all nonnegative integers supported on the respective places, including zero. Put $`A=U\cup V`$. Every integer has a unique decomposition in $`U\times V`$ by splitting its bits. Subdividing the places of either color into two or four infinite classes realizes that color as a sum of two or four infinite sets respectively.

In a length-$`L`$ run assigned to $`V`$ the bits of a sum from $`U+U`$ encode either zero or one, since at most one carry enters the run. For each fixed run this periodic condition has density $`2^{1-L}`$. Arbitrarily large $`L`$ show that $`U+U`$ has upper density zero, and the same holds for $`V+V`$. Elsewhere there are exactly two ordered representations. Thus even with exact coverage, the large counts in (4) and (11) can occur on a set of natural density zero.

For the second qualification take $`X=2^L M-1`$, where $`M`$ is the bottom place value of the length-$`L`$ run of $`V`$. Both color prefixes have size $`\sqrt{X+1}`$ by equal counts of assigned positions. Thus $`\sum_{n\le X}r_A(n)\le4(X+1)`$. The $`U`$ prefix lies below $`M`$, while every member of the $`V`$ prefix has form $`jM+b`$ with $`0\le j\lt2^L`$ and $`0\le b\lt M/2^L`$ by the preceding run. Let $`D`$ consist of the positive differences of the $`V`$ prefix together with the integers from 1 to $`2M`$. There are $`O(2^L M/2^L)=O(M)=o(X)`$ such differences.

Up to $`2M`$ all cross differences are selected. Above $`2M`$, every vertex has a $`V`$ endpoint and at most one vertex can be mixed by uniqueness. In any pair of vertices one is therefore a $`V,V`$ pair. The distances of the other vertex's $`V`$ endpoint to those two endpoints are exactly the two cross differences. Both are selected. With $`v`$ vertices this gives $`e_2=\binom v2`$. For $`r=2v`$ or $`2v+1`$, the value of $`(r-2)(r-6)-8e_2`$ is respectively $`12-12v`$ or $`5-8v`$. Hence $`H_{D,A}`$ vanishes throughout the prefix. This rules out replacing $`P_D`$ by $`|D|`$ in (13) under the first moment hypothesis alone.

The general problem would require an argument for arbitrary bases. For example, coverage and an eventual cap of nine have yet to force the concentration contradicted by (7) or any of the decompositions above. All the thresholds here are fixed. Erdős problem 28 remains open.
