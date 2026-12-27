# A block test for the number of sites visited exactly r times

OpenAI Codex and Cinna Davis · 26 December 2026

Start a simple random walk at $`S_0=0`$ on the integers. Its increments $`\xi_i=S_i-S_{i-1}`$ are independent fair signs. Write

```math
L_n(x)=\#\{0\le t\le n:S_t=x\},\qquad
f_r(n)=\#\{x\in\mathbb Z:L_n(x)=r\},\qquad r=1,2,\ldots .
```

Question 13 of P. Erdős and P. Révész, *Problems and Results on Random Walks* (1987), §2.4, p. 62, appears at <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=4>.

> For every $`r`$ ($`r`$ may depend on $`n`$) investigate
> $`\liminf_{n\to\infty} f_r(n)`$ and $`\limsup_{n\to\infty} f_r(n)`$.

We give a necessary and sufficient series test for the two displayed limits for each prescribed sequence. The summands count finite walks. The point is that divergence forces infinitely many successes on **one walk**, even though each count uses its whole history.

## 1. Which blocks succeed?

Put $`B_j=2^{2^j}`$ and $`I_j=[B_j,B_{j+1})\cap\mathbb Z`$ for $`j\ge0`$. The first blocks are $`\{2,3\}`$ and $`\{4,\ldots,15\}`$. In each block choose a deterministic yes-or-no test of the list of histograms

```math
\left((f_k(n))_{k\ge1}\right)_{n\in I_j}.
```

Let $`X_j`$ indicate success on the walk. For a word $`w`$ of signs use its partial sums, including the empty sum, as the walk. Define

```math
p_j=2^{-B_{j+1}}\#\{w\in\{-1,1\}^{B_{j+1}}:X_j(w)=1\}.
```

All words start at time zero. The last sign is unused since the last time tested is $`B_{j+1}-1`$. Deleting that sign halves both counts in the fraction. Thus $`p_j=\mathbb E X_j`$.

**Block frequency theorem.** Fix the tests in advance. Write $`A_J=\sum_{j=0}^J p_j`$ and $`N_J=\sum_{j=0}^J X_j`$. Almost surely,

* if $`\sum_j p_j\lt\infty`$, only finitely many blocks succeed,
* if $`\sum_j p_j=\infty`$, then $`N_J/A_J\to1`$.

A block contributes at most one, however many times in it meet a given condition. Sections 2 and 3 give independent proofs of the variance bound used in §4 to finish the theorem.

**Application to Question 13.** Fix an infinite deterministic set $`T\subseteq\{0,1,\ldots\}`$ and deterministic positive integers $`r(n)`$ for $`n\in T`$. Taking all times gives the original setting. Write $`F_n=f_{r(n)}(n)`$. Use the preceding word counts for the two tests

```math
\begin{aligned}
p_j^{\ge}(m)&=2^{-B_{j+1}}\#\{w:\exists n\in T\cap I_j,\ F_n(w)\ge m\}, \quad m\ge1,
\\ p_j^{\le}(m)&=2^{-B_{j+1}}\#\{w:\exists n\in T\cap I_j,\ F_n(w)\le m\}, \quad m\ge0 .
\end{aligned}
```

Both tests fail in an empty window. In a block with several observations, both can succeed. Almost surely,

```math
\begin{aligned}
\limsup_{\substack{n\to\infty\\n\in T}}F_n
 &=\sup\left(\{0\}\cup\left\{m\ge1:\sum_j p_j^{\ge}(m)=\infty\right\}\right),
\\ \liminf_{\substack{n\to\infty\\n\in T}}F_n
 &=\inf\left\{m\ge0:\sum_j p_j^{\le}(m)=\infty\right\}=0 .
\end{aligned}
```

Here $`m`$ ranges over integers, an unbounded supremum is $`+\infty`$ and $`\inf\varnothing=+\infty`$. Indeed a threshold occurs infinitely often exactly when infinitely many of these finite blocks contain an occurrence. Apply the theorem at all integer thresholds and intersect countably many probability-one events. Integer values make the threshold formulas exact.

Only the last equality, the evaluation at zero, uses the companion proof, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-occupation-counts/PROOF.md>. Its Theorem 2 gives the result at all times. For arbitrary $`T`$, use the estimates in that proof. Equation (16) in §7 gives a uniform positive lower bound on $`\mathbb P(f_r(n)=0)`$ for $`r\ge r_0`$. The last two paragraphs of §10 give a positive probability bounded away from zero for all large $`n`$ that **every** visited site has more than $`r_0`$ visits. Together they give a constant $`c>0`$ for all levels and all large times. Choosing one prescribed observation in each nonempty late block gives $`p_j^{\le}(0)\ge c`$ there. Infinitely many such blocks exist.

No spacing or growth condition is imposed. A target greater than $`n+1`$ gives zero, while level zero would count infinitely many unvisited sites and is excluded. The exceptional set can depend on $`T`$ and $`r`$. On each path the choice $`r(n)=L_n(0)`$ makes $`F_n\ge1`$ always, so the zero conclusion cannot hold simultaneously for all sequences.

The convention on p. 59 includes time zero, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=1>. To count only visits at times $`1,\ldots,n`$, use the walk $`S_{t+1}-S_1`$ for $`0\le t\le n-1`$. Move each observation $`(n,r(n))`$ to $`(n-1,r(n))`$ before forming the blocks. This preserves each count exactly.

## 2. Coupling two histories

Take any two histories of length $`b\ge2`$ steps. Translate each path so that its endpoint is zero. Translation preserves the histograms. We will couple the continuations so that, with probability at least $`1-C/b`$, the translated positions and all site counts agree at **every** time from $`b^{16}`$ onward. Throughout, $`C`$ denotes a positive absolute constant that can change between bounds.

**The required correction.** Write $`D`$ for the first translated count vector minus the second at time $`b`$, and $`e_z`$ for a unit mass at $`z`$. Both vectors are supported on $`[-b,b]`$. The position at time $`t`$ relative to the endpoint has parity $`b-t`$, so $`D`$ sums to zero on each parity class separately. Set

```math
c_x=\sum_{\substack{z\le x-1\\z\equiv x-1\pmod 2}}D(z).
```

The coefficients vanish outside $`[-b+1,b-1]`$. Since $`c_{z-1}-c_{z+1}=-D(z)`$,

```math
-D=\sum_x c_x(e_{x+1}-e_{x-1}),\qquad
q=\sum_x |c_x|\le 2b(b+1).
```

Indeed each partial sum is a difference of two counts in $`[0,b+1]`$.

**One trial.** Process the nonzero coefficients in increasing order of $`x`$. Travel together with fresh fair steps until reaching $`x`$. For the first walk take a fresh uniform two-step word. For the second interchange $`(+,-)`$ and $`(-,+)`$ and keep the two other words unchanged. The endpoints agree again after the pair. Only the middle visit can change the difference, adding

```math
U(e_{x+1}-e_{x-1}),\qquad
\mathbb P(U=1)=\mathbb P(U=-1)=1/4,\quad
\mathbb P(U=0)=1/2 .
```

Travel together back to $`x`$ before each retry. When the sum of the trial coefficients at $`x`$ first reaches $`c_x`$, go directly from the common endpoint to the next center. After the last trial take identical steps forever. All common visits cancel from the difference.

At each decision time either a fresh sign or a whole pair is chosen. In either marginal the chosen unit is uniform conditional on the joint past at that boundary. This gives probability $`2^{-d}`$ for any prescribed next $`d`$ signs by induction on $`d`$, conditioning on the completed unit. If just one sign is requested at the start of a pair, its first sign is fair. The decision never depends on the middle of a pair.

**Time to finish.** For a simple symmetric walk $`W`$ started at zero let $`\tau_a`$ be the first hitting time of $`a\ge0`$. For integers $`a,v\ge1`$ reflection at $`a`$ gives

```math
\mathbb P(\tau_a>v)=\mathbb P(-a\le W_v\lt a)\le Ca/\sqrt v .
```

The bound uses the maximal binomial atom. In particular all fixed travel distances are covered almost surely.

Use independent lists of random signs for travel and of uniform pairs for trials. Multiply each trial's $`U`$ by the sign of the current target $`c_x`$. This sign is determined by earlier trials. By symmetry the directed coefficients are independent with the same law as $`U`$ (continue with fresh dummy trials if needed). Their partial sums hit the successive cumulative sums of $`|c_x|`$ without overshoot. The number $`K`$ of trials is therefore the first hitting time of $`q`$ for this lazy walk, zero if $`q=0`$. Among $`v`$ trials the number of nonzero steps has law $`\mathrm{Bin}(v,1/2)`$ and, conditional on their locations, the nonzero signs are fair and independent. The chance of fewer than $`v/4`$ is exponentially small in $`v`$. Thus $`K`$ is finite almost surely and

```math
\mathbb P(K>b^6)\le Cq/b^3+e^{-c b^6}\le C/b
```

for an absolute $`c>0`$.

Condition on the entire list of trial words. This fixes $`K`$, the centers, and the endpoint after each trial, leaving the travel signs fresh. There is one wait before each trial, including travel to the first center. Each distance is at most $`2b+2`$. By symmetry and the strong Markov property the sum of the waits has law $`\tau_a`$ with $`a`$ the sum of these distances. Indeed one can concatenate first passages to successive levels with those nonnegative spacings, allowing zero spacings. On $`K\le b^6`$ we have $`a\le(2b+2)b^6`$. The conditional probability of travel taking more than $`b^{16}-b-2b^6`$ steps is at most $`Cb^7/b^8`$. Adding the time of the prefix and the trial pairs proves the asserted coupling bound.

**Variance.** Let $`\mathcal F_b`$ record the first $`b`$ signs. For $`j\ge4`$ take $`b=B_{j-4}`$, so $`B_j=b^{16}`$. Hold one prefix fixed and average the other over its original distribution. The two block outcomes agree whenever coupling succeeds. Consequently

```math
\left|\mathbb E(X_j\mid\mathcal F_b)-p_j\right|\le C/B_{j-4}.
```

For $`i\le j-5`$, $`X_i`$ is already known at time $`b`$. Multiply by $`X_i`$ and average to bound the absolute covariance by $`Cp_i/B_{j-4}`$. For each $`i`$ there are at most four closer later indices, each costing at most $`p_i`$ since both $`\mathbb E(X_iX_j)`$ and $`p_ip_j`$ lie in $`[0,p_i]`$. Sum first over $`j>i`$, using $`\sum_{k\ge0}1/B_k\lt\infty`$, and add the diagonal variances to obtain

```math
\mathop{\mathrm{Var}} N_J\le C A_J . \tag{1}
```

## 3. An alternative proof by entropy

The block theorem also follows from classical entropy identities for random walks on groups. See V. A. Kaimanovich and A. M. Vershik, *Random Walks on Discrete Groups: Boundary and Entropy* (1983), Propositions 1.2–1.3, p. 464, <https://math.bme.hu/~gabor/oktatas/SztoM/KaimVer.1983.pdf#page=9>. We give the argument for this walk.

Record $`Z_n=(S_n,L_n-e_0)`$, so the second coordinate counts arrivals at steps $`1,\ldots,n`$. A prefix with state $`(s,u)`$ followed by a fresh walk with state $`(t,v)`$ gives

```math
(s+t,u+\theta_s v),\qquad (\theta_s v)(x)=v(x-s).
```

This is the wreath product representation of an occupation field. N. James and Y. Peres give the corresponding rule for departures, counting times $`0,\ldots,n-1`$, in *Cutpoints and Exchangeable Events for Random Walks* (1996), p. 856, <https://www.mathnet.ru/php/getFT.phtml?jrnid=tvp&option_lang=rus&paperid=3239&what=fullt#page=3>. Given $`S_n`$, adding $`e_0-e_{S_n}`$ to the arrival field gives the departure field.

Write $`H_n=H(Z_n)`$ for Shannon entropy with natural logarithms. Let $`\Xi_b=(\xi_1,\ldots,\xi_b)`$. For each fixed prefix the displayed map is injective in the fresh state, so $`H(Z_n\mid\Xi_b)=H_{n-b}`$ for $`b\le n`$. In terms of mutual information,

```math
I(\Xi_b;Z_n)=H_n-H_{n-b},\qquad
H_n-H_{n-1}=I(\xi_1;Z_n).
```

The second quantity is nonincreasing in $`n`$ by data processing, since $`Z_n`$ is a Markov chain. Thus the mean of the last $`b`$ increments of entropy is at most the mean of all $`n`$, and $`H_0=0`$. Together with a bound on the range this gives

```math
I(\Xi_b;Z_n)\le b H_n/n,\qquad H_n\le C\sqrt n\log(n+2)\quad(n\ge1).
```

Indeed the two extremes and the endpoint cost at most $`3\log(2n+1)`$ in entropy. Given them, the field costs at most $`\log(n+1)`$ per site in the visited interval. Its expected length is at most $`1+2\mathbb E\max_{t\le n}|S_t|\le1+4\sqrt n`$ by the martingale maximal inequality.

Now let $`j\ge2`$, $`b=B_{j-2}`$ and $`n=B_j=b^4`$. For $`i\le j-3`$, $`X_i`$ is a function of $`\Xi_b`$, and $`X_j`$ uses only $`Z_n`$ and fresh signs after $`n`$. Data processing and Pinsker's inequality give

```math
|\mathop{\mathrm{Cov}}(X_i,X_j)|
 \le \sqrt{I(X_i;X_j)/2}
 \le \sqrt{I(\Xi_b;Z_n)/2}
 \le C\sqrt{(\log b)/b}.
```

For the first inequality compare the joint law to the product law on the event that both indicators equal one. Their probability difference is the covariance. Relative entropy can only decrease on passing to this binary event by the log-sum inequality. Binary relative entropy with second parameter $`p\in(0,1)`$ has minimum zero at $`p`$ and second derivative $`1/(x(1-x))\ge4`$ in the first parameter $`x`$. This gives the stated bound, with degenerate cases immediate.

The last bound is summable over $`j`$ even after multiplication by $`j`$, the maximum number of earlier indices. At most two closer later indices per $`i`$ cost at most $`p_i`$ each as in §2. This proves $`\mathop{\mathrm{Var}} N_J\le C(1+A_J)`$, which suffices in place of (1).

## 4. From variance to frequency

If $`\sum_j p_j\lt\infty`$, the first Borel–Cantelli lemma applies. Otherwise let $`J_k`$ be the first index with $`A_{J_k}\ge k^2`$ for $`k\ge1`$. Since $`p_j\le1`$, we have $`k^2\le A_{J_k}\le k^2+1`$. Either variance estimate gives, by Chebyshev's inequality,

```math
\mathbb P\left(\left|N_{J_k}/A_{J_k}-1\right|>\varepsilon\right)
 \le C/(\varepsilon^2 k^2).
```

Apply Borel–Cantelli for every positive rational $`\varepsilon`$. Almost surely $`N_{J_k}/A_{J_k}\to1`$. For $`J_k\le J\le J_{k+1}`$,

```math
\frac{N_{J_k}}{A_{J_{k+1}}}
 \le \frac{N_J}{A_J}
 \le \frac{N_{J_{k+1}}}{A_{J_k}} .
```

Both bounds tend to one since $`A_{J_{k+1}}/A_{J_k}\to1`$. This proves the block frequency theorem.

## 5. What the series computes

For either threshold test one can count avoiding words. Start at time zero with weight one on $`(0,e_0)`$. At each step send the full integer weight of $`(s,L)`$ to each of $`(s\pm1,L+e_{s\pm1})`$, adding weights when states coincide. Discard a new state exactly when its time belongs to $`T\cap I_j`$ and its count satisfies the chosen inequality. This processes even the part of the walk before the block. By induction the remaining weights count prefixes with no success so far. If their sum after $`B_{j+1}`$ steps is $`a`$, the desired fraction is $`1-a/2^{B_{j+1}}`$. More general tests of the list of histograms may require storing additional history.

Each fraction is a finite dyadic rational given the observations and targets in that block. The number of states can be prohibitive. Even for computable targets no algorithm can always decide whether the unscaled limsup is positive. Given a machine on a fixed input, take all times and put $`r(n)=n+1`$ unless it has halted within $`n`$ steps, then use $`r(n)=1`$. For $`n\ge1`$ the walk has visited at least two sites, so no site has $`n+1`$ visits. If the machine halts, the first hits of successive positive integers give singletons at arbitrarily late times almost surely by recurrence. A decision procedure would decide halting.

For direct growth conditions on the targets near the upper envelope of local time see <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-occupation-counts/BOUNDARY.md>. Finding a scale that gives a positive finite normalized limsup for regular growing levels is a separate question, recorded by Péter Major in Remark 4 of *On the Set Visited Once by a Random Walk* (1988), p. 126, <https://users.renyi.hu/~major/articles/random-walk.pdf#page=10>. The block test can check exceedances of a proposed scale at rational thresholds. It does not supply such a scale.
