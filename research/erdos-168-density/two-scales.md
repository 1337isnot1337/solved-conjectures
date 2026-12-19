# The three approximation rates for the density in Erdős 168

**Partial result for [issue 1362](https://github.com/1337isnot1337/solved-conjectures/issues/1362), 14 December 2026.** We find the exponential rate of approximation by a rational ordering slope in three large-digit regimes. The rates on the two sides of an exceptional convergent differ by a factor of two. In each regime the extremal density would be a Liouville number. We do not know that the continued fraction of the actual slope enters any of these regimes infinitely often.

## Statement

Use the [fixed-label sum and correction](README.md#1-replace-the-boundary-correction-by-fixed-labels) derived from [Li, Li and Yang, Theorems 1.1 and 1.2](https://arxiv.org/pdf/2612.11149v1). Put $`\alpha=\log_2 3`$. The maximum size of a subset of the first $N$ positive integers avoiding every triple $`\{m,2m,3m\}`$, divided by $N$, tends to

```math
\rho=R(\alpha),\qquad R(\theta)=49/54-T(\theta)/3,\qquad
T(\theta)=\sum_{i\ge0,\ j\ge1} 2^{-i}3^{-j}e_\theta(i,j).
```

Here $`e_\theta`$ is the jump of the minimum of the three counts when processing the events in order of $`i+\theta j`$. The weights stay fixed when the order changes. At a convergent $`p/q=p_n/q_n`$ of $`\alpha=[a_0;a_1,\ldots]`$, use the one-sided order $`\beta`$ at $p/q$ facing $`\alpha`$. Let

```math
 A=a_{n+1},\qquad D=1+\sum_{k=0}^n a_k,\qquad
 \epsilon=\mathop{\mathrm{sgn}}(\alpha-p/q).
```

**Theorem.** Along any sequence of indices tending to infinity satisfying a row below, $`R(\beta)`$ is rational, eventually differs from $`\rho`$, and

```math
 \frac{-\log_2|\rho-R(\beta)|}{p A}\longrightarrow \lambda .
```

| Condition | Additional hypothesis | $`\lambda`$ | Upper bound for the logarithm of the denominator |
| --- | --- | ---: | --- |
| $`3\nmid p+q`$ | $`A\to\infty`$ | $1$ | $O(p)$ |
| $`3\mid p+q`$, $`\epsilon=+1`$ | $`A/D\to\infty`$ | $3$ | $O(pD)$ |
| $`3\mid p+q`$, $`\epsilon=-1`$ | $`A/D\to\infty`$ | $3/2$ | $O(pD)$ |

The earlier [three-crossing](large-digits.md) and [third-return](exceptional.md) arguments proved transcendence under the respective hypotheses. We use their estimates and separate the first possible changes of the actual jumps. In particular the last row depends on the modified labels of the optimization problem.

## Separating terms of the same size

We will use the following consequence of the [p-adic Subspace Theorem, Theorem 9.2](https://pub.math.leidenuniv.nl/~evertsejh/dio17-9.pdf). Suppose $M$ tends to infinity and there are a fixed number of terms

```math
 z_i=c_i 2^{-h_i}3^{-k_i},
 \qquad h_i=x_iM+o(M),\qquad k_i\log_2 3=y_iM+o(M),
```

with integer exponents, nonzero rational coefficients of height $`2^{o(M)}`$ and distinct fixed pairs $`(x_i,y_i)`$ of the same total $`\lambda`$. Height means the maximum of the absolute numerator and denominator in lowest terms. Then

```math
 \left|\sum_i z_i\right|=2^{-\lambda M+o(M)}. \tag{1}
```

The upper bound is immediate, as is the one-term case. A saving by $`2^{-\delta M}`$ for fixed $`\delta>0`$ infinitely often would put the integer vectors obtained by clearing denominators into finitely many proper rational subspaces. Indeed their sizes are $`2^{O(M)}`$. Using coordinate forms at infinity, 2 and 3 gives a product at most $`2^{o(M)}`$, since clearing powers of 2 and 3 leaves the product unchanged and the other factors of the common denominator have size $`2^{o(M)}`$. Replacing one coordinate at infinity by the sum saves a factor $`2^{-\delta M+o(M)}`$. In any fixed nontrivial rational relation on a subsequence, the participating 2-adic valuations, including the fixed multipliers, would be $`-x_i M+o(M)`$. Their minimum is unique for large $M$, an impossibility.

For the first row of the theorem use [the swap expansion and its nonvanishing argument](large-digits.md#1-keep-all-crossings-in-the-first-strip). If $r/s$ is the next convergent then $`r=pA+O(p)`$. Up to sign the difference of the two sums is

```math
 2^{-r}U-3^{-s}V+O(2^{-6r/5}),
 \qquad U=\frac{X Q(X)}{1-X^3},\quad V=\frac{Y Q(Y)}{1-Y^3},
```

where $`X=2^{-p},Y=3^{-q}`$. The coefficients of the quadratic polynomial $Q$ have logarithmic height $O(p)$, and [the two equations cannot hold together](large-digits.md#3-the-two-equations-cannot-hold-together) shows that $U,V$ cannot both vanish for large indices. With $M=r$ the pairs are $`(1,0),(0,1)`$ since $`s\log_2 3=r+o(1)`$. Apply (1) to the nonzero terms. The [period bound](README.md#2-periods-of-an-auxiliary-rational-order) gives the denominator estimate.

## A fixed threshold at nonexceptional convergents

The first row has a consequence going beyond unbounded next digits. Define

```math
 L=\limsup_{\substack{n\to\infty\\3\nmid p_n+q_n}}\frac{p_{n+1}}{p_n}.
```

**If $L>22$, then $`\rho`$ is transcendental and $`\mu(\rho)\ge(1+L)/6`$.** In particular infinitely many next digits at least 23 on these indices suffice, without a condition on the numerator-plus-denominator residue of the next convergent.

Here is a denominator calculation proving this. Choose $`\eta>0`$ with $`22+\eta\lt L`$. Consider the pairs with $`r\ge(22+\eta)p`$. In the first-row expansion above one can replace the error by $`O(2^{-2r-p})`$. Indeed the [periodic extension of each crossing](large-digits.md#1-keep-all-crossings-in-the-first-strip) agrees with the original crossing for the larger offset range $`0\le i\lt r,\ 1\le j\lt s`$. With $`u_k=r+kp,\ v_k=s+kq`$, both offsets are smaller than their respective displacements, so the tie still has two events. In the first group of rows all floor arguments have multiplier of absolute value at most $j$, in the second at most $`v_k-1`$. In the third group, after translation, all nonempty rows have multiplier below $`v_k`$ for both floors, since $`i\lt r`$ and $`pv_k/q=u_k\pm1/q`$. Thus the Farey comparison remains exact. Offsets outside this range cost $`O(2^{-r})`$ in weight, multiplied by a total displacement weight $`O(2^{-r-p})`$. All other inversions have displacement $`a(p,q)+b(r,s)`$ with $`a\ge1,b\ge2`$, giving the claimed error by two geometric sums.

Put $`d=2^{3p}-1,\ f=3^{3q}-1,\ H=27d^2 f^2`$. The coefficients of the polynomial in the first-row expansion have common denominator dividing $27df$. The extra denominators in $U,V$ divide $d,f$ respectively, by multiplying numerator and denominator by $`2^{3p}`$ or $`3^{3q}`$. Thus $`u=HU,\ v=HV`$ are integers, with

```math
 H\ll 2^{12p},\qquad |u|,|v|\ll 2^{11p}.
```

They cannot both vanish. For clarity, the [proof ruling out simultaneous zeros](large-digits.md#3-the-two-equations-cannot-hold-together) still applies. Its small-offset table uses only convergence of the slopes to the irrational limit and the residues. Its moving-offset floor comparison uses $`v_3/v_k\lt2`$, which holds with room to spare here since $`s/q=r/p+o(1)`$. The comparisons at bounded distance from the ends use the same limiting nonintegral floors. Finally $`X/Y\to1`$ still holds.

If $`T(\alpha)=T(\beta)`$, put $`z_1=2^{-r}u,\ z_2=3^{-s}v`$. Then

```math
 |z_1-z_2|\ll 2^{11p-2r},\qquad |z_2|\ll 2^{11p-r}.
```

One zero coordinate is impossible since the other then has modulus at least $`2^{-r+o(1)}`$. At 2 and 3 the product of the four coordinate absolute values is at most $`2^r3^s`$. With the difference and the second coordinate at infinity the entire product is therefore

```math
 \ll 2^{22p-r}\le 2^{-\eta r/(22+\eta)}.
```

Clearing by $`2^r3^s`$ preserves the product and gives integer coordinates of size $`2^{O(r)}`$. The same Subspace Theorem would force a fixed rational ratio $`z_1/z_2`$ on an infinite subsequence of coincidences. This would give $`3^s/2^r`$ height $`O(2^{11p})`$, whereas its height is at least $`2^r`$. Hence the approximations are eventually distinct from the limit.

Now $`|\rho-R(\beta)|\ll 2^{-r-p}`$ while the denominator is $`O(2^{6p})`$. Integer separation excludes rationality. For an algebraic irrational the [five-coordinate argument](README.md#5-the-infinite-criterion) uses only this error and denominator formula after the noncoincidence step. It gives the same contradiction here. Taking $r/p$ tending to $L$ gives the stated irrationality exponent bound.

For example the abstract digit pattern in the [window note](digit-windows.md#4-scope-and-checks) with appended pairs $`(j,24)`$ instead of $`(j,3)`$ has growing digits only after exceptional convergents. The intervening nonexceptional convergents have next digit 24 and their successors are exceptional, so the earlier first-crossing congruence fails there. The new bound would cover this pattern if it occurred in the tail of the logarithm ratio with those residues.

## Comparing an exceptional order to its one-sided limit

Now $`3\mid p+q`$. We use the [varying-digit construction](exceptional.md#1-varying-one-digit) with $p,q$ fixed initially. Write

```math
 \theta_N=\frac pq+\frac{\epsilon}{q^2(N+\gamma)},\qquad
 0\lt\gamma\lt2,\quad \theta_A=\alpha.
```

Use $`(u,v)=(i/p,j/q)`$ for the positive sign and $`(u,v)=(j/q,i/p)`$ for the negative sign. Write the weight as $`P^u Q^v`$ in the corresponding order of the bases $`2^{-p},3^{-q}`$. Thus $P>Q$. The symbol $Q$ here is a base, independent of the polynomial above.

For both the perturbed order and its limit, list coordinates relative to the ordinary event color $`c=i-j\bmod3`$ in order $`c,c+1,c-1`$ when $`q\equiv1\bmod3`$, and $`c,c-1,c+1`$ when $`q\equiv2\bmod3`$. Let $W$ be three times the preceding counts with their mean subtracted before multiplication. Write

```math
 w_0=(-1,0,1),\qquad w_1=(0,1,-1),\qquad w_2=(1,-1,0).
```

By the [strip calculation](exceptional.md#2-counts-along-long-strips), uniformly on the box $`0\le u,v\le4N`$,

```math
 W_{\theta_N}=U(u)+V(v)+O(D),\qquad W_\beta=uw_0+vw_2+O(D).
 \tag{2}
```

Here $U,V$ start at zero and have respective slopes $`w_l,w_{2-l}`$ on strip $`lN\lt t\lt(l+1)N`$, with subscripts modulo three. The limit estimate follows by sending the varying digit to infinity with the event fixed. The jump equals one precisely if every minimizing coordinate receives a label. The label is $c$ except on row 1, where it is $c-1$, and row 3, where both are added.

### Where the first change can occur

For an absolute $C$, all sufficiently large $N$ compared with $D$ satisfy

```math
 e_{\theta_N}(i,j)=e_\beta(i,j)
 \quad\text{if}\quad u+v\lt\lambda N-CD,
 \qquad \lambda=\begin{cases}3&\epsilon=1,\\3/2&\epsilon=-1.\end{cases}
 \tag{3}
```

To check this, the preceding length in row $j+h$ is the positive part of $`i-\lfloor\theta_N h\rfloor`$, with the corresponding one-sided floor for $`\beta`$. For $`0\lt |h|\lt q(N+\gamma)`$ those floors agree. This follows from the distance of a nonintegral multiple of $p/q$ to the nearest integer, and from the tie convention at integral multiples. Positive indices with nonzero length satisfy $`h\le i/\theta_N`$ or $`h\le iq/p`$, and negative indices satisfy $`|h|\le j`$. In the box, $`i/\theta_N=iq/p+O(1/q)`$. Thus if both coordinates are below $N-2$, nothing changes.

For the positive sign set $s=u+v$ and assume $`s\lt3N-CD`$. We can use the following cases, assigning coordinates within two units of a boundary to either adjacent strip in (2), at bounded cost.

* If $`v\ge N-2`$, the row is ordinary. The first coordinate is above the second for the limit by $`2v-u=3v-s`$ up to $O(D)$. For the perturbed order the same gap is $`3N-s+O(D)`$ when $`N\le v\le2N`$ and $`u\le2N`$, by adding the two strip vectors. When $`v\ge2N`$ and $`u\le N`$ it is again $`3N-s+O(D)`$. The bound on $s$ ensures these ranges suffice. Both jumps vanish.
* For $`v\lt N-2`$ and $`2N-2\le u`$, the first coordinate is strictly minimal in both orders. Indeed the perturbed vector is $`(s-3N)w_2+O(D)`$, and the limit has gaps $`2v-u`$ and $`v-2u`$ from the first coordinate to the others, up to $O(D)$. The labels are the same in the two orders.
* In the remaining range $`v\lt N-2,\ N-2\le u\lt2N-2`$ the first coordinate is below the third in both orders. For the perturbed order their difference is $`s-3N+O(D)`$ and for the limit it is $`v-2u+O(D)`$. **The first and second coordinates have exactly the same difference in the two orders.** Only positive indices $h$ can change. At each change the floor goes up by one, and $`ph\equiv-1\bmod q`$ since the perturbation is less than $2/q$. Any lost last label is in an ordinary row and has color
```math
 c-\frac{(p+q)h+1}{q}\equiv c-q^{-1}\pmod3 .
```
  Here the inverse is modulo three. This is the third coordinate in our ordering. Hence even a tie between the first two coordinates is preserved.

For the negative sign assume $`s\lt3N/2-CD`$. If $`u\ge N-2`$, then $`v\lt N/2-CD+2`$ and the row is ordinary. The differences of the first coordinate from the second and third are respectively $`2v-u`$ and $`s-3N`$ up to $O(D)$ in the perturbed order, with the latter replaced by $`v-2u`$ in the limit. Both jumps equal one. If $`v\ge N-2`$, then $`u\lt N/2-CD+2`$. The second coordinate is uniquely minimal in both orders. In the perturbed order the first minus second is $`3N-s`$ and the third minus second is $`3N-2v`$, up to $O(D)$. In the limit these are $`2v-u`$ and $`u+v`$, up to $O(D)$. This proves (3), including the modified rows.

### Showing that a term survives

Use the [finite exponential expansion](exceptional.md#3-a-finite-sum-with-small-rational-coefficients) in the box $`0\le u,v\le4N`$. In the notation there, subtract the reference jumps, whose full sum is $B$. On each of finitely many progressions $`N=N_0+Kh`$, with $`0\le N_0\lt K`$, the result is

```math
 T(\theta_N)= B+\sum_{a,b} c_{a,b}P^{aKh}Q^{bKh}
                 +O(P^{4N}+Q^{4N}). \tag{4}
```

The finite list of nonnegative rational pairs and $K$ are absolute, with $aK,bK$ integral. The coefficients have height at most $`2^{O(pD)}`$ and are fixed as $N$ varies in the progression for fixed $p,q,\gamma,\epsilon$. Boundaries at fixed rational multiples of $N$ are allowed by the same affine subdivision. Exponent pairs from a rectangle lie in its normalized closure after division of coordinates by $N$.

Letting $N$ tend to infinity **for fixed convergent** gives $`B+c_{0,0}=T(\beta)`$ by summable domination. This also proves the required height bound. When $`\epsilon=1`$, the [third-return calculation](exceptional.md#4-detecting-a-coefficient-at-the-third-return) already gives $`c_{3,0}\ne0`$.

For $`\epsilon=-1`$, we prove $`c_{0,3/2}\ne0`$. Cut out the rectangle

```math
 0\le u\le N/8,\qquad 5N/4\le v\le7N/4 .
```

Use the difference $`e_{\theta_N}-e_\beta`$ there. This substitution is legitimate, as the rational order has exactly affine counts on residue progressions by the [rational-order argument](rational-orders.md), with constants $O(D)$ by (2) at the initial representatives. Alternatively the limit jumps on this rectangle are constant on each row type by the calculation below. The subtracted limit contribution here has no term at $`(0,3/2)`$, since its horizontal sum is a geometric progression with endpoints at $5N/4$ and $7N/4$ up to rounding. The same is true of the original reference contribution. No other rectangle has $`(0,3/2)`$ in its normalized closure.

On this rectangle the perturbed and limit vectors in (2), up to $O(D)$, are

```math
 (N-u,v-2N,N-v+u),\qquad (v-u,-v,u).
```

The first coordinate is above the second in both. All ordinary jumps vanish. For $j=1,3$ the jump is one exactly when the coordinate of $c-1$ is the unique minimum, since $c$ cannot be minimal. In the limit the second coordinate wins. Thus **all nonzero differences have the same sign**, positive for $`q\equiv1\bmod3`$ and negative for $`q\equiv2\bmod3`$. The third minus the second coordinate in the perturbed order is $`3N-2v+u+O(D)`$. A change requires $`v\ge3N/2-O(D)`$. Conversely take $j=1$ and the first column with $`v\ge3N/2+C_1D`$ for a sufficiently large absolute $C_1$. It is in the rectangle for large $N$ and gives a change.

Hence for fixed $p,q$ the absolute weighted difference on this rectangle is bounded above and below by positive multiples of $`Q^{3N/2}`$ as $N$ grows. The upper estimate sums two geometric tails. In its finite expansion the bases are distinct by unique factorization, so its largest surviving base must be $`Q^{3K/2}`$. This proves the asserted nonvanishing. In particular one must keep the modified rows even at very large horizontal coordinates.

### Returning to the actual digit

Take $N=A$ and now let the convergent vary along the sequence in the theorem. Set $M=pA$. Since $`q\log_2 3=p+o(1)`$ and $`pD=o(M)`$, (3) and the geometric tails give

```math
 |T(\alpha)-T(\beta)|\le 2^{-\lambda M+o(M)}.
```

Indeed each weight is at most $`2^{-(p-o(1))(u+v)}`$ and the box has $O(M^2)$ terms. Outside the box the error is $`2^{-4M+o(M)}`$.

From any subsequence select a further one with fixed progression and fixed nonzero support in (4). After removal of the constant term the least total $`a+b`$ is at most $`\lambda`$ by the surviving term. By (1), applied with the bases swapped if necessary, the sum at that least total has exactly its predicted exponential rate. Every higher total is separated by a fixed positive gap and the tail has rate four. The upper estimate forces the least total to equal $`\lambda`$. This proves the two exceptional rows.

## Consequences for rational approximation

Each row gives nonzero errors smaller than every fixed inverse power of the denominator, eventually. The reduced denominators must tend to infinity by convergence through distinct-from-limit values. Thus **if any row applies along an infinite sequence, the density is Liouville**. In particular, even the weaker hypothesis that $`\rho`$ is not Liouville forces the [continued fraction bound](exceptional.md#6-a-consequence-for-rational-approximations-to-the-logarithm-ratio)

```math
 |\alpha-a/b|\ge b^{-2}\exp(-C\sqrt{\log b})
```

for all sufficiently large positive denominators $b$. Indeed the next digits at nonexceptional convergents are then bounded, and at exceptional ones they are $O(D)$, exactly the inputs to that argument.

There is also a quantitative implication if $`\mu(\alpha)=2+t>2`$, where $`\mu`$ is the ordinary irrationality exponent. For every

```math
 1\lt \nu\lt \frac{(1+t)^2}{1+2t}
```

there are infinitely many reduced rationals $a/b$ with

```math
 0\lt |\rho-a/b|\lt \exp\big(-(\log b)^\nu\big). \tag{5}
```

To see this, $t$ is finite by the [linear forms bound used earlier](README.md#5-the-infinite-criterion). The usual convergent error estimates give $`t=\limsup_n (\log a_{n+1})/\log q_n`$. Indeed $`|q_n\alpha-p_n|`$ is between $`1/(q_{n+1}+q_n)`$ and $`1/q_{n+1}`$, and it is least among positive denominators below $`q_{n+1}`$ by the same [unimodular basis argument](exceptional.md#6-a-consequence-for-rational-approximations-to-the-logarithm-ratio). For fixed $`\delta>0`$, all large $k$ satisfy

```math
 a_k\le q_{k-1}^{t+\delta},\quad
 q_k\ge a_k q_{k-1},\quad
 a_k\le q_k^{(t+\delta)/(1+t+\delta)}.
```

There are only $`O(\log q_n)`$ earlier terms by Fibonacci growth. Thus $`D\le q_n^{t/(1+t)+o(1)}`$ on letting $`\delta`$ decrease. Select indices with $`A=q_n^{t+o(1)}`$, and pass to a single row of the theorem. The hypothesis holds since $`t>t/(1+t)`$. The negative logarithm of the error is $`q_n^{1+t+o(1)}`$ while the logarithm of the reduced denominator is at most $`q_n^{(1+2t)/(1+t)+o(1)}`$. These bounds give (5).

## Checks and limitations

Run `python3 -B check_scales.py` in this directory. The [checker](check_scales.py) sorts events directly by integer keys, including tied blocks in the rational order. It checks the onset on sample triangles on both sides of both denominator classes, and the sign and row support in the rectangle used above. These finite tests do not certify the asymptotics. The proof uses the earlier [source screen](SOURCES.md), the three-crossing estimates, the strip expansion and the Subspace Theorem. Author checks only, without independent review or Lean verification.

No recurrence hypothesis in the theorem has been verified for the full continued fraction of $`\log_2 3`$. For example the [growing digit pattern](digit-windows.md#4-scope-and-checks) with appended pairs $`(j,3)`$ still evades these criteria. Irrationality of the actual density remains open here.
