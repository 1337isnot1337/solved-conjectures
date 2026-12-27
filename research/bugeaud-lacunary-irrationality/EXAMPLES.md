# When digit ratios suffice and when bounded changes alter the exponent

OpenAI Codex and Cinna Davis · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3209)

For an increasing sequence $`n=(n_j)`$ of positive integers with $`\liminf n_{j+1}/n_j>1`$, let $`\mu(n)`$ denote the irrationality exponent of $`\sum_j2^{-n_j}`$.

**Theorem A.** Suppose that for every $`l\ge1`$ and every nonzero $`h\in\mathbb Z^l`$,

```math
 \left|\sum_{i=1}^l h_i n_{j+i}\right|\longrightarrow\infty
 \qquad(j\to\infty).
 \tag{1}
```

Then

```math
 \mu(n)=\max\left(2,\limsup_{j\to\infty}\frac{n_{j+1}}{n_j}\right).
 \tag{2}
```

For example, $`n_j=\lfloor\sqrt{j}\,\rho^j\rfloor`$, after discarding a finite prefix, has exponent $`\max(2,\rho)`$ for every real $`\rho>1`$.

**Theorem B.** Given any $`\eta>0`$ and any finite real $`\tau>2`$, there are two such lacunary sequences $`n,n'`$ with

```math
 \sup_j|n_j-n'_j|\lt\infty,\qquad
 \sup_j\max\left(\frac{n_{j+1}}{n_j},\frac{n'_{j+1}}{n'_j}\right)\lt1+\eta,
 \qquad \mu(n)=\tau,\qquad\mu(n')=2 .
 \tag{3}
```

In particular, even knowing every position to bounded additive error does not determine the answer to [Bugeaud Problem 10.40](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=238). The bound on the perturbation in (3) can depend on $`\eta,\tau`$. We do not assert (1) for the sequences in Theorem B.

## 1. A test using Hankel determinants

We use Sections 3–5 of the [finite window proof](https://github.com/1337isnot1337/solved-conjectures/blob/cfe64d3aa03e011ea8cd4eadc0c5a0e4810b5792/research/bugeaud-lacunary-irrationality/README.md). Here is the implication we need. Suppose $`2\lt t\lt\mu(n)`$. For sufficiently small $`\delta>0`$ put $`h=1+\delta`$, so $`2h\lt t`$. Along an infinite sequence of integer scales $`N`$ coming from the approximating denominators, retain a consecutive window of positions containing every $`n_j`$ in

```math
 (\delta N,(t+1)N].
```

One may enlarge the window at either end as long as it has bounded length and all its positions are between positive constant multiples of $`N`$. The omitted earlier terms still have common denominator at most $`2^{\delta N}`$ and the omitted later tail is still at most $`2^{1-(t+1)N}`$.

Suppose on a subsequence the window sum is a fixed Laurent polynomial $`S`$ evaluated at $`X_N=(2^{-v_{1,N}},\ldots,2^{-v_{d,N}})`$. We require that $`v_N/N\to\lambda`$ and $`|a\cdot v_N|\to\infty`$ for every nonzero integral vector $`a`$. Give $`X^a`$ weight $`a\cdot\lambda`$, and assume every term of $`S`$ has positive weight. The quotient lemma gives polynomials $`P,Q`$ in the Laurent ring, $`Q\ne0`$, with

* all weights of $`Q`$ in $`[0,h]`$,
* all weights of $`P`$ at most $`h`$,
* no weights below $`t`$ in $`QS-P`$.

Also $`P`$ has no negative weight, by the first and third properties.

Introduce independent indeterminates $`Y_i`$. For an auxiliary integer $`L\to\infty`$, substitute

```math
 X_i=Y_i T^{\lfloor L\lambda_i\rfloor}
 \tag{4}
```

and work over the field $`\mathbb Q(Y_1,\ldots,Y_d)`$. A fixed monomial of weight $`w`$ now has degree $`Lw+O(1)`$ in $`T`$, and the independent variables keep distinct monomials distinct. Write $`F(T)`$ for the image of $`S`$. For large $`L`$ it is an ordinary polynomial with zero constant term. Multiplying both images of $`P,Q`$ by the same bounded nonnegative power of $`T`$ if needed, we obtain ordinary polynomials $`P_L,Q_L`$ of degrees at most $`m=\lfloor h L\rfloor+O(1)`$, with $`Q_L\ne0`$, for which

```math
 \operatorname{ord}_0(Q_LF-P_L)\ge tL-O(1).
 \tag{5}
```

Here the constants are fixed after the subsequence has been chosen. The order of the zero polynomial is infinite.

For $`F(T)=\sum_{j\ge1} f_j T^j`$ call an integer $`b>0`$ normal if

```math
 H_b(F)=\det(f_{i+j+1})_{0\le i,j\lt b}\ne0.
```

Include zero as normal by convention. If $`b>m`$ and (5) holds then necessarily

```math
 m+b\ge tL-O(1).
 \tag{6}
```

In fact, if the order were greater than $`m+b`$, the coefficients of degrees $`m+1,\ldots,m+b`$ would give a null vector for this Hankel matrix. Its first $`m+1`$ coordinates are the coefficients of $`Q_L`$ in descending order from degree $`m`$, followed by zeros. This is impossible.

We will find normal indices that contradict (6).

## 2. Reflection with independent coefficients

Start with positions $`0\lt p_1\lt\cdots\lt p_l`$ and independent coefficient variables, so $`F=\sum_i Y_i T^{p_i}`$. Maintain a list of normal indices, starting with zero. On appending a term $`YT^p`$ with a new variable $`Y`$, keep the old list and adjoin

```math
 p-a \qquad\text{for every listed } a\lt p/2 .
 \tag{7}
```

Old determinants remain nonzero upon setting $`Y=0`$. In the determinant of size $`p-a`$, the entries equal to $`Y`$ occur on an antidiagonal of length $`p-2a`$ in the last $`p-2a`$ rows and columns. The coefficient of $`Y^{p-2a}`$ is, up to sign, the old determinant of size $`a`$. This proves (7). Inductively each listed determinant even has a monomial with coefficient $`\pm1`$.

After a nonempty prefix, the list reaches its last position. The largest gap in the ordered list is at most

```math
 \max\bigl(\{p_1\}\cup\{p_{i+1}-2p_i: i\lt l\}\bigr).
 \tag{8}
```

Indeed if the previous endpoint is $`b`$ and $`p\ge2b`$, reflection extends the list with the old gaps in reverse order and a possible middle gap $`p-2b`$. At equality $`b`$ itself is already present. If $`p\lt2b`$, reflecting just the entries below $`p-b`$ fills the interval from $`b`$ to $`p`$ with gaps at most the previous maximum. The gap at the join is bounded by the old gap containing $`p-b`$, using the gap to its left if it is itself listed. This argument for extension works for **any** existing list ending at $`b`$ when the new coefficient is independent.

## 3. Proof of Theorem A

Truncation at $`n_j`$ gives an odd numerator over $`2^{n_j}`$ with error at most $`2^{1-n_{j+1}}`$. Together with Dirichlet this gives the lower bound in (2). Suppose the right side $`R`$ is finite and $`R\lt t\lt\mu(n)`$. Choose $`\delta`$ so small that

```math
 R(1+\delta)+R\delta\lt t .
```

Take the original window of Section 1. Its length is bounded by lacunarity. Pass to a subsequence with fixed length and limiting normalized positions $`\lambda_i`$. The first has $`\lambda_1\le R\delta`$, and the last has $`\lambda_l\ge(t+1)/R>h`$, by the limsup ratio bound on the preceding and following steps. In particular the window is nonempty for large $`N`$. Consecutive limits are strictly increasing and satisfy $`\lambda_{i+1}\le R\lambda_i`$. We take $`v_N`$ to be the positions themselves. Condition (1) gives the required divergence. Thus $`S=\sum X_i`$ and (4) has exactly the form of Section 2 with $`p_i=\lfloor L\lambda_i\rfloor`$.

Stop appending terms at the first position greater than $`m`$. The normal indices so found remain normal in the full polynomial. By (8) some normal $`b>m`$ satisfies

```math
 b\le m+\max\{R\delta L,(R-2)m\}+O(1).
```

This gives $`m+b\le(Rh+R\delta)L+O(1)`$, contradicting (6).

For the stated example, expand $`\sqrt{j+i}`$ in powers of $`1/j`$ after factoring out $`\sqrt j`$. Some $`\sum_i h_i \rho^i i^k`$ is nonzero for $`0\le k\lt l`$ by the Vandermonde determinant. Taking the least such $`k`$ gives a nonzero leading term proportional to $`\rho^j j^{1/2-k}`$ since $`\binom{1/2}k\ne0`$. Rounding contributes only $`O(1)`$. This proves (1), and the ratios tend to $`\rho`$. ∎

## 4. Two sequences with the same positions up to a bounded error

Fix $`\eta>0`$ and $`\tau>2`$. Choose a large integer $`a`$ and an integer $`b`$ such that

```math
 c:=\frac{b+1}{\tau}-1\in(a-1,a-1/2).
 \tag{9}
```

This is possible for arbitrarily large $`a`$ since the interval for $`b`$ has length $`\tau/2>1`$. Thus $`b>2c+1`$. Require $`a\ge4`$, $`1/c\lt\tau-2`$, and take $`a`$ so large that all the ratios

```math
 \frac ac,\quad \frac{a+1}{a},\quad\frac{b+2}{b}
```

are strictly less than $`\min(2,1+\eta)`$. Fix $`1\lt\rho\lt\min(2,1+\eta)`$. Take $`M_i=2^{i^2}`$ for all sufficiently large integers $`i`$. Begin with the following real positions at each scale:

```math
 cM_i,\quad aM_i,(a+1)M_i,\ldots,bM_i,\quad (b+2)M_i .
```

Call the entries from $`aM_i`$ through $`bM_i`$ the block. Between $`(b+2)M_i`$ and $`cM_{i+1}`$ fill in a geometric progression with the two indicated endpoints and

```math
 \left\lceil\log_\rho\left(\frac{cM_{i+1}}{(b+2)M_i}\right)\right\rceil
```

steps. The step ratios tend to $`\rho`$. Positions outside the blocks are called ordinary.

In the first sequence the block positions remain $`kM_i`$ for $`a\le k\le b`$. In the second they become $`kM_i-k^2`$. At ordinal index $`j`$ take an ordinary position in both sequences to be its floor plus the same integer in $`[0,j]`$, to be specified next. All changes are negligible compared with the position itself, by geometric growth. The finitely many limiting ratios are strictly between one and $`\min(2,1+\eta)`$. We may discard a common finite prefix to secure strict increase and the desired ratio bounds everywhere. Finite changes to the sum by rationals preserve the exponent, since adding a fixed rational multiplies denominators by at most a fixed constant in either direction.

Choose the ordinary positions so that every fixed nonzero integral linear combination of a bounded consecutive run of positions, involving at least one ordinary position with nonzero coefficient, diverges in absolute value as the run goes to infinity. Here the assertion concerns the runs where such an ordinary term occurs. To see this, process ordinary indices in order in the first sequence. At index $`j`$ take a slowly growing integer $`K_j\to\infty`$ with $`(2K_j+1)^{2K_j+2}\le j`$. For each coefficient list on indices from $`j-K_j`$ to $`j+K_j`$ with entries in $`[-K_j,K_j]`$, nonzero coefficient at $`j`$ and zero coefficients at all later **ordinary** indices, require that the sum have absolute value greater than $`K_j`$. All block positions are fixed in advance. Each list forbids at most $`2K_j+1`$ integer choices and there are at most $`(2K_j+1)^{2K_j+1}`$ lists. Hence a choice exists among $`j+1`$ possibilities. Apply these requirements for sufficiently large $`j`$. Looking at the last ordinary term with nonzero coefficient proves the assertion. It holds also in the second sequence, since a fixed linear combination changes by a bounded amount.

Write $`n,n'`$ for the resulting sequences. We already have $`\sup_j|n_j-n'_j|\le b^2`$. To bound $`\mu(n)`$ from below, keep the terms before the $`i`$th block and replace that block and everything later by the infinite progression of ones at $`k M_i`$ for all $`k\ge a`$. If $`p_i=cM_i+o(M_i)`$ is the preceding ordinary position, the resulting number is

```math
 \sum_{n_j\le p_i}2^{-n_j}
 +\frac{2^{-(a-1)M_i}}{2^{M_i}-1}.
```

For large $`i`$ it has denominator at most $`2^{p_i}(2^{M_i}-1)`$, because $`p_i>(a-1)M_i`$. The error is $`O(2^{-(b+1)M_i})`$, since the next ordinary position is $`(b+2)M_i+o(M_i)`$. This gives $`\mu(n)\ge (b+1)/(c+1)=\tau`$.

## 5. Normal indices across a block

We now prove the two upper bounds. Write $`R=\tau`$ for the first sequence, $`R=2`$ for the second. If the exponent exceeds $`R`$, take $`t`$ between them and choose $`\delta>0`$ with

```math
 R(1+\delta)+2\delta\lt t.
 \tag{10}
```

Use the window in Section 1. If a block meets it, include the entire block and the ordinary positions immediately preceding and following that block. There can be at most one block in the enlarged window for large $`N`$, since $`M_{i+1}/M_i\to\infty`$. Its size is still bounded and all positions are comparable to $`N`$, as the block length and adjacent ratios are bounded. The first normalized position is at most $`2\delta+o(1)`$ and the last at least $`(t+1)/2-o(1)`$, since the ratios are eventually below two.

Take a subsequence with fixed window pattern and convergent normalized positions. If there is no block, the argument of Section 3 applies with ratio bound two on the window. Otherwise take as coordinates of $`v_N`$ the ordinary positions and the single number $`M_i`$. These coordinates satisfy the divergence condition of Section 1. Indeed a fixed relation involving an ordinary coordinate can be multiplied by $`a`$ to replace $`M_i`$ by the first unperturbed block position $`aM_i`$ and then handled by the choice of ordinary positions. A nonzero multiple of $`M_i`$ alone diverges.

Let $`D=\lfloor L\lim(M_i/N)\rfloor`$ in the substitution (4), where the limit is along the chosen subsequence. Thus $`D`$ is a positive constant times $`L`$ up to bounded error. In increasing order of powers the polynomial takes the form

```math
 F(T)=F_0(T)+\sum_{k=a}^b A_k Z^k T^{kD}+F_1(T).
 \tag{11}
```

Here $`Z`$ is the variable for $`M_i`$, each term of $`F_0,F_1`$ has its own independent coefficient variable, and

```math
 A_k=1 \quad\text{in the first sequence},\qquad
 A_k=2^{k^2}\quad\text{in the second}.
```

The last position of $`F_0`$ is $`p=cD+O(1)`$ and the first of $`F_1`$ is $`(b+2)D+O(1)`$. The floor in (4) accounts for the bounded errors. Use the list of Section 2 for $`F_0`$. It reaches $`p`$ with gaps at most the first position $`p_1\le 2\delta L+O(1)`$, by (8). These indices stay normal on adding the block, by setting $`Z=0`$. For now set all variables of $`F_1`$ to zero.

We use a reflection inside the block. Take an index $`x`$ of the prefix list and an integer $`a\le k\le b`$ with $`2x\lt kD`$. In the first sequence require $`k=b`$. In the second any such $`k`$ is allowed. We claim

```math
 kD-x\quad\text{is normal.}
 \tag{12}
```

Choose a monomial in the ordinary variables with coefficient $`\pm1`$ in $`H_x(F_0)`$. In the determinant of size $`kD-x`$ consider the coefficient of this same monomial in the ordinary variables. Each contributing permutation has exactly $`x`$ ordinary entries and $`kD-2x`$ block entries. The sum of the positions used in a determinant of size $`l`$ is $`l^2`$, since $`\sum_{i=0}^{l-1}(i+\sigma(i)+1)=l^2`$. The ordinary monomial contributes positions summing to $`x^2`$. Thus if the block entries use indices $`k_j`$,

```math
 D\sum_j k_j=(kD-x)^2-x^2=kD(kD-2x).
```

Their mean is $`k`$. The contribution where all $`k_j=k`$ uses the entire antidiagonal of position $`kD`$, with ordinary minor of size $`x`$. Its coefficient is $`\pm A_k^{kD-2x}`$ after removing the common power of $`Z`$. For $`k=b`$ there is no other possibility. In the second sequence every other choice has $`\sum_j k_j^2>(kD-2x)k^2`$ and hence is divisible by a strictly higher power of two. This proves (12).

**Second sequence.** For each $`k=a,\ldots,b`$ reflect the prefix indices $`x\le p`$ with $`2x\lt kD`$ as in (12). For the first extension the old endpoint is $`p`$, and for the subsequent ones it is $`(k-1)D`$. Each endpoint $`e`$ satisfies $`0\lt kD-e\le D+O(1)`$ and $`kD-e\lt kD/2`$ for large $`L`$. The prefix list runs from zero to $`p>D`$. Its entries below $`kD-e`$ suffice to keep the gap at the join and all new gaps at most $`p_1`$, just as in (8). Thus the normal list reaches $`bD`$ with gaps at most $`p_1`$.

**First sequence.** Reflection at $`bD`$ gives a list from $`bD-p`$ to $`bD`$ with gaps at most $`p_1`$ since $`2p\lt bD`$. There is one further normal index

```math
 H=p+D.
```

To see this, replace the block by the infinite progression, giving the rational function

```math
 F_0(T)+\frac{Z^a T^{aD}}{1-Z T^D}.
```

Its numerator and denominator in this expression after addition are relatively prime. Its numerator has degree exactly $`H`$ since $`p+D>aD`$. Its expansion agrees with (11) through degree $`2H-1`$ because $`(b+1)D>2H`$. If the Hankel determinant at $`H`$ vanished, a null vector, read in reverse as in Section 1, would give a nonzero polynomial $`Q_1`$ of degree at most $`H-1`$ and some $`P_1`$ of degree at most $`H-1`$ with $`Q_1 F-P_1`$ of order at least $`2H`$. The same would hold for the rational function. Clearing its denominator gives a polynomial of degree at most $`2H-1`$ vanishing to order at least $`2H`$. This is impossible by coprimality and the numerator degree. Thus $`H`$ is normal.

The gap from $`p`$ to $`H`$ is $`D\le(\tau-2)p`$ for large $`L`$ by our choice of $`c`$. The gap from $`H`$ to $`bD-p`$ is

```math
 (b+1)D-2H=(\tau-2)H+O(1).
```

**Conclusion.** In either case our list reaches $`bD`$ with every gap starting at $`x`$ bounded by $`p_1+(R-2)x+O(1)`$. Append the remaining ordinary terms of $`F_1`$ one at a time by (7). Each new position is less than twice the preceding one for large $`L`$. Hence each new gap is bounded by the largest previous gap, and the same bound in terms of its starting point holds. The final endpoint exceeds $`m`$ since $`(t+1)/2>h`$. The first listed index $`b'`$ above $`m`$ satisfies

```math
 m+b'\le Rm+p_1+O(1)\le (Rh+2\delta)L+O(1),
```

contrary to (6) and (10). This proves both upper bounds, completing the proof of Theorem B. ∎
