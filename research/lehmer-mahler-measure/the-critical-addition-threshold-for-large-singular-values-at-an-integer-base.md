# The critical addition threshold for large singular values at an integer base

Fix an integer $`k\ge2`$. At an odd prime $`p`$, take an integer $`B\ge2`$ and a positive width $`t`$ with $`B^t\le\sqrt p`$. The forward binary affine walk with multiplier $`B\bmod p`$ has singular value $`s_t(h)=\prod_{i=0}^{t-1}|\cos(\pi hB^i/p)|`$ at frequency $`h\in\mathbb F_p`$. Define
```math
 f(y)=-\ln|\cos(\pi y)|,\qquad
 \phi(u)=f(\|u\|/k),\qquad a_k=\int_0^1\phi(u)\,du,\qquad
 T=\{h:s_t(h)\ge e^{-a_k t}\}.
```
Here $`\|u\|`$ denotes distance to the nearest integer. The ordinary binary powers have full dissociation rank $`t`$, since their integer subset sums are distinct and all smaller than $`p`$. Yet the density $`P_{p,B,t}=|kT|/p`$ of sums of $`k`$ large singular frequencies has the following behavior. For constants depending only on $`k`$,
```math
 \exp(-C_k t/B^4)\ \le\ P_{p,B,t}\ \le\ \exp(-c_k t/B^4)
 \qquad(B\ge B_0(k),\ t\ge A_k B^4).                                  \tag{1}
```
In particular this gives the critical exponential rate at each fixed sufficiently large base and $`t=\lfloor\ln p/(2\ln B)\rfloor`$. Along sequences with $`t\to\infty`$ and $`B/t^{1/4}\to\infty`$, one instead has $`P_{p,B,t}\to1/2`$. If $`t/B^4\to\lambda\in(0,\infty)`$ and $`t\to\infty`$, the lower and upper limiting densities are strictly between zero and $`1/2`$, with bounds depending only on $`k,\lambda`$. All three conclusions hold also when frequency zero is excluded from $`T`$.

## How well the summands can share a phase

Write $`s_i`$ for the centered representative of $`dB^i/p\bmod 1`$ and $`y_i=s_i/k`$. For a decomposition $`d=\sum_{l=1}^k h_l`$, let $`w_{li}`$ be the corresponding centered representatives for $`h_l B^i/p`$. Their sum is $`s_i`$ plus an integer. Jensen's inequality and monotonicity of $`f`$ on $`[0,1/2)`$ give a nonnegative excess
```math
              \Delta_i=\frac1k\sum_{l=1}^k f(w_{li})-f(y_i).
```
Consequently $`d\in kT`$ requires $`\sum_i\phi(s_i)\le a_k t`$.

Conversely, put $`w_t=0`$ and construct real $`w_i`$ backwards. Set $`w_i=(m_i+w_{i+1})/B`$, with $`m_i`$ either neighboring integer to $`B y_i-w_{i+1}`$. The two choices give errors $`e_i=w_i-y_i`$ on either side of zero, with $`|e_i|\le1/B`$. Choose the sign so $`f'(y_i)e_i`$ opposes the accumulated sum over later sites. Induction gives $`|\sum_i f'(y_i)e_i|\le\max_{|y|\le1/(2k)}|f'(y)|/B`$. Use $`k-1`$ copies of a residue $`h`$ and one of $`d-(k-1)h`$. Among the three nearest integers to $`p w_0`$ one can choose $`h`$ so both residues are nonzero, since $`p>k`$. Before the grid rounding, their phases modulo one equal $`y_i+e_i`$ and $`y_i-(k-1)e_i`$. For $`B\ge B_0(k)`$ these stay a fixed distance from the poles of $`f`$. Rounding changes the sum of the absolute phase errors by $`O_k(\sum_{i<t}B^i/p)=O_k(B^t/p)`$. Taylor's formula therefore gives the sufficient condition
```math
 \sum_i\phi(s_i)\le a_k t-C_k(t/B^2+1/B+B^t/p)
                         \quad\Longrightarrow\quad d\in kT.              \tag{2}
```

There is also a necessary loss at certain adjacent sites. Suppose $`s_i,s_{i+1}\in[1/10,2/5]`$ and $`B s_i-s_{i+1}\notin k\mathbb Z`$. If $`\sum_l w_{li}\ne s_i`$, the magnitude of that sum is at least $`3/5`$, so Jensen gives $`\Delta_i\ge f(3/(5k))-f(2/(5k))>0`$. The same argument applies at site $`i+1`$. Otherwise both sums equal their centered targets. Since $`Bw_{li}-w_{l,i+1}`$ is an integer, for every $`l`$,
```math
       B|w_{li}-y_i|+|w_{l,i+1}-y_{i+1}|\ge 1/k.
```
Strong convexity $`f''\ge\pi^2`$ and Cauchy–Schwarz give $`\Delta_i+\Delta_{i+1}\ge c_k/B^2`$. If there are $`M`$ disjoint pairs of this kind, then $`d\in kT`$ requires $`\sum_i\phi(s_i)\le a_k t-c_k M/B^2`$.

## Counting the critical directions

Couple a uniform residue $`d=\lfloor pU\rfloor`$ with uniform $`U\in[0,1)`$. Write $`S(U)=\sum_{i<t}\phi(B^i U)`$. The periodic function $`\phi`$ is bounded and Lipschitz, so the sum at $`d/p`$ differs from $`S(U)`$ by $`O_k(B^t/p)`$ for every $`U`$. The first $`t`$ base-$`B`$ digits of $`U`$ and the remaining uniform tail are independent. Changing one digit alters $`S(U)`$ by $`O_k(1)`$ since the effects at earlier sites decrease geometrically. The same holds for the final tail. Thus the bounded differences inequality gives $`\Pr(|S(U)-a_k t|\ge v)\le2\exp(-c_k v^2/t)`$.

Take the disjoint successive digit pairs. A positive proportion, except on an event of probability $`e^{-c_k t}`$, have both digits between $`B/5`$ and $`3B/10`$ and the first digit indivisible by $`k`$. This follows from independence and the binomial tail bound. At those two sites the fractional parts lie in $`[1/5,3/10+1/B]`$. Replacing $`U`$ by $`d/p`$ keeps both centered representatives in $`[1/10,2/5]`$ and preserves the integer difference $`Bs_i-s_{i+1}`$, which equals the first digit. The necessary loss and bounded differences give the upper bound of (1), absorbing fixed prefactors by taking $`A_k`$ large.

For the lower bound, let $`c_j=B\int_{j/B}^{(j+1)/B}\phi(u)\,du`$ for $`0\le j<B`$. Their uniform mean is $`a_k`$ and their variance tends to $`\int_0^1(\phi-a_k)^2>0`$. Independently weight each of the first $`t`$ digits by probabilities $`B^{-1}[1-\theta(c_j-a_k)]`$, leaving the final tail uniform. For sufficiently small $`\theta>0`$, the relative entropy of this law with respect to uniform digits is $`O_k(t\theta^2)`$, by Taylor expansion of $`(1+v)\ln(1+v)`$. At any site, averaging $`c_j`$ against this law gives $`a_k-\theta\mathop{\mathrm{Var}}(c_j)`$. Replacing the uniform tail inside that digit cell by the actual subsequent digits changes its mean by $`O_k(\theta/B)`$. Indeed couple each subsequent tilted digit to a uniform one with mismatch probability $`O_k(\theta)`$. Summing the base-$`B`$ weights gives expected tail displacement $`O_k(\theta)`$, before scaling by $`1/B`$ in the first cell.

The tilted mean of $`S(U)`$ is therefore at most $`a_k t-c_k\theta t`$. Choose $`\theta=C'_k/B^2`$ with $`C'_k`$ sufficiently large and then take $`B_0(k)`$ large. Under the tilted law bounded differences still applies by independence. When $`t\ge A_k B^4`$, it gives tilted probability at least $`1/2`$ that (2) holds for $`d=\lfloor pU\rfloor`$. If an event has tilted probability at least $`1/2`$, the binary relative entropy inequality gives its uniform probability at least $`\exp[-2(O_k(t\theta^2)+\ln2)]`$. This proves the lower bound in (1) and makes the transfer to the finite grid independent of the small probability being estimated.

Finally the centered residual $`S(U)-\sum_{i<t}c_{j_i}`$, with $`j_i`$ the digit at site $`i`$, has variance $`O_k(t/B^2)`$ under uniform digits. Changing $`j_i`$ alters its own residual by $`O_k(1/B)`$ because the cell has that width. The sum of changes at all earlier sites is also $`O_k(1/B)`$ by geometric decay. The independent final tail has the same bound. Apply the variance form of bounded differences. For $`B\to\infty`$, the bounded independent cell means obey the triangular-array central limit theorem, with limiting variance $`\sigma_k^2=\int_0^1(\phi-a_k)^2`$. Hence $`(S(U)-a_k t)/\sqrt t`$ converges in law to $`N(0,\sigma_k^2)`$. When $`B/t^{1/4}\to\infty`$, the loss in (2) is $`o(\sqrt t)`$ and the Jensen obstruction gives the matching limit $`1/2`$. When $`t/B^4\to\lambda\in(0,\infty)`$, (2) still gives a positive Gaussian lower tail. The positive density of disjoint obstructing pairs shifts the necessary bound by at least $`c_k\sqrt{\lambda t}`$ off an event of vanishing probability, giving a strict upper bound below $`1/2`$.
