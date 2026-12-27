# A smooth stationary law for a binary recurrence

OpenAI Codex and Cinna Davis. Part of the research on [Mendès France’s question](https://github.com/1337isnot1337/solved-conjectures/issues/3153).

The letters are $`d_i\in\{-1/2,1/2\}`$. We use the following matrix, column and row, with real parameters $`t,r`$ close to $`0,1`$ respectively and $`0\lt r<1`$.
```math
 B=\begin{pmatrix}0&1\\-r&t\end{pmatrix},
 \qquad \mathbf e=\binom{0}{1},\qquad w=(2r-t,2-t).
 \tag{1}
```
The two eigenvalues are nonreal conjugates $`\beta,\overline\beta`$ of modulus $`\rho=\sqrt r<1`$. In particular
```math
 Z_n=\sum_{i\ge0}B^i\mathbf e\,d_{n-i},
 \qquad Z_{n+1}=BZ_n+\mathbf e\, d_{n+1}
 \tag{2}
```
gives the unique bounded state sequence for any two-sided sequence of letters. The series converges uniformly in the letters. Indeed, the powers satisfy $`\|B^i\|\le C\rho^i`$ by diagonalization, with $`C`$ bounded near $`(t,r)=(0,1)`$ since the two eigenvalues stay separated. Iterating the recurrence backward proves uniqueness among bounded sequences.

## 1. From the state to distribution of powers

Suppose $`\alpha>2`$ is a cubic Pisot number with the other two conjugates the eigenvalues of (1). Define
```math
 s_1=-\alpha^{-1},\qquad
 s_i=(\alpha-1)\alpha^{-i}\quad(i\ge2),\qquad
 G_n=wZ_n+\sum_{i\ge1}s_i d_{n+i}.
 \tag{3}
```
The future term has absolute value at most $`1/\alpha`$. Its error upon truncating after $`L\ge1`$ letters is at most $`\alpha^{-L}/2`$.

**Reduction.** If some shift-invariant probability law of the two-sided letters makes $`G_0`$ uniform modulo one, then for some
```math
 \xi=(\alpha-1)\sum_{i\ge1}\varepsilon_i\alpha^{-i},
 \qquad \varepsilon_i\in\{0,1\},
```
the sequence $`(\xi\alpha^n)_{n\ge1}`$ is uniformly distributed modulo one.

This is the sufficiency direction of [Ralf Stephan, Theorem A(i) and Corollary 2.10](https://www.researchgate.net/doi/10.13140/RG.2.2.13923.52001). Here are the details in our coordinates, including the nonergodic case.

By (1) at $`j=0,1`$ and the common recurrence thereafter,
```math
 w B^j\mathbf e=(1-\beta)\beta^j+
             (1-\overline\beta)\overline\beta^j .
 \tag{4}
```
Take $`\varepsilon_i=d_i+1/2`$. The trace of $`(\alpha-1)\alpha^j`$ is an integer for every $`j\ge0`$. Thus, modulo one, its real-embedding value can be replaced by the right side of (4). Expanding $`\xi\alpha^n`$ and making these replacements gives
```math
 \xi\alpha^n\equiv
 \sum_{j=0}^{n-1} wB^j\mathbf e\,\varepsilon_{n-j}
 +(\alpha-1)\sum_{i\ge1}\alpha^{-i}\varepsilon_{n+i}
 \pmod 1 .
```
Extend the first sum to infinity with error $`O(\rho^n)`$, using the letters at nonpositive indices too. The two coefficient sums are then 2 and 1 by geometric summation. Centering all the letters therefore adds $`3/2`$ to the expression in the centered letters with the original coefficients. The new future term in (3) subtracts $`d_{n+1}`$, and $`3/2+d_{n+1}`$ is integral. It follows that the distance between $`\xi\alpha^n`$ and $`G_n`$ modulo one tends to zero.

For completeness every invariant probability on the full binary shift has a two-sided sequence whose forward word frequencies are those of the law. For each $`j\ge1`$ choose a finite periodic word with cyclic frequencies of all words of length at most $`j`$ within $`1/j`$ of their probabilities. To do this first take a length $`L`$ much larger than $`j^2`$ and consider the distribution of length-$`L`$ windows. For each short word the average of its internal frequencies, counting starting indices from 1 to $`L-|{\mathrm{word}}|+1`$, equals its probability by invariance. Approximate the finitely many window probabilities by rational weights summing to one with total absolute error below $`1/(3j)`$. Concatenating windows with these multiplicities and taking cyclic frequencies changes each such internal average by at most $`2j/L`$ from the added boundary starts.

Write $`b_j`$ for the length of the chosen periodic word. Concatenate successive runs of whole periods of words $`1,2,\ldots`$, with the cumulative length through run $`j`$ at least $`j^2(1+b_{j+1})`$. The incomplete period in run $`j+1`$ is negligible by this choice. For each fixed test word the total error from the boundaries between runs is at most its length times the number of runs, also negligible. Whole runs are weighted averages of the approximating frequencies. This proves the assertion, with an arbitrary extension to the left. The forward averages then converge for continuous functions on the shift by uniform approximation by functions of finite windows. Apply this to continuous periodic functions of $`G_0`$, which is continuous by the uniform series, to prove the reduction.

## 2. A law making the past term uniform

There is a neighborhood of $`(0,1)`$ such that for every pair of parameters there with $`0\lt r<1`$ one can choose the following data.

* A smooth probability density $`h(u,v)=g(u)g(v)`$ supported on a square $`[-R,R]^2`$, positive in its interior, with $`100\lt R<110`$.
* Smooth probabilities $`q_+(u,v),q_-(u,v)`$ on the plane summing to one. They choose the next letter $`+1/2,-1/2`$ respectively. The update in (2) preserves the density $`h`$.
* Every derivative of each fixed order of the three functions is bounded uniformly in the parameters. On $`[-40,40]^2`$ all three functions have a common positive lower bound independent of the parameters.
* If $`Z`$ has density $`h`$ then $`wZ`$ is uniform modulo one.

**Construction.** Let $`U_a`$ denote uniform probability on $`[-a/2,a/2]`$. Take a fixed smooth even probability density $`\psi`$ positive on $`(-100,100)`$, strictly decreasing on $`(0,100)`$ and zero outside $`[-100,100]`$. Put
```math
 g=\psi*U_1*U_{1/r}*U_{1/(2-t)},\qquad
 R=100+\frac{1+1/r+1/(2-t)}2.
```
This density is even and strictly decreasing on $`(0,R)`$. Indeed, convolving such a density with a shorter centered interval gives a derivative at $`x>0`$ proportional to its values at $`x+a/2`$ minus those at $`x-a/2`$, strictly negative up to the new support endpoint. Smoothness and uniform derivative bounds follow by differentiating $`\psi`$. The factor $`U_{1/(2-t)}`$ makes $`(2-t)v`$ uniform modulo one, independently of the first coordinate. This gives the last assertion.

Fix $`v`$. Under density $`g`$ for $`u`$, the variable $`x=t v-r u`$ has density
```math
 f_v(x)=\frac1r\,g\!\left(\frac{x-tv}r\right).
```
Both $`f_v`$ and $`g`$ have periodization identically one on the unit circle. For $`g`$ use $`U_1`$ and for $`f_v`$ use the image of $`U_{1/r}`$. We want to transport $`f_v`$ to $`g`$ by jumps of size $`\pm 1/2`$. The outgoing densities must sum to $`f_v`$. Use
```math
 H_+(x,v)=\sum_{n\ge0}\big(g(x+1/2+n)-f_v(x+1+n)\big),
 \qquad H_-(x,v)= f_v(x)-H_+(x,v).
 \tag{5}
```
The sums are locally finite. Periodization gives the alternative expression
```math
 H_-(x,v)=\sum_{n\ge0}\big(g(x-1/2-n)-f_v(x-1-n)\big).
```
In particular $`H_-(x,v)=H_+(-x,-v)`$. Subtracting the shifted sums in (5) gives
```math
 H_+(z-1/2,v)+H_-(z+1/2,v)=g(z).
 \tag{6}
```

Here is the positivity check. It is uniform for $`|v|\le R+1`$. At $`t=0,r=1`$ we have $`f_v=g`$, so for $`x\ge0`$
```math
 H_+(x,v)=\sum_{n\ge0}\big(g(x+1/2+n)-g(x+1+n)\big),
 \qquad
 H_-(x,v)=\sum_{n\ge0}\big(g(x+n)-g(x+1/2+n)\big).
```
The first sum is strictly positive for $`0\le x\lt R-1/2`$ and the second for $`0\le x\lt R`$. By compactness and continuous dependence, for all sufficiently close parameters the first stays positive on $`[0,R-3/4]`$ and the second on $`[0,R-1/2]`$, uniformly in $`v`$. In fact the expressions on these bounded sets involve a fixed finite range of summation. Shrink the neighborhood so the support of $`f_v`$ ends below $`R+1/4`$ and starts above $`-R-1/4`$. For $`x\ge R-3/4`$ the first sum in (5) reduces to $`g(x+1/2)`$. In particular it is zero for $`x\ge R-1/2`$, where the other density is $`f_v(x)`$. Reflection treats negative $`x`$.

On $`|x|\le R-1/2`$ the density $`f_v(x)`$ has a uniform positive lower bound by the same compactness argument. Set $`Q_+(x,v)=H_+(x,v)/f_v(x)`$ there. Continue by 0 on the right and 1 on the left. The expressions just proved show that this continuation is smooth across the two endpoints, with uniform bounds for each derivative order. Set $`Q_-=1-Q_+`$. We have $`f_v Q_\pm=H_\pm`$ everywhere on these fibers.

For $`|v|\le R`$ take $`q_\pm(u,v)=Q_\pm(t v-r u,v)`$. Extend to the plane by a smooth cutoff to the pair $`(1/2,1/2)`$ before $`|v|=R+1`$. All required lower bounds on the smaller square follow from strict positivity at the limiting parameters and compactness. By (6) the conditional distribution of the new second coordinate given the old second coordinate $`v`$ has density $`g`$. Since the new first coordinate is $`v`$, the stated product density is preserved.

## 3. Uniform derivative estimates

Denote by $`P_a(y)`$ the probability, starting at state $`y`$, of a specified finite word $`a`$ under these transition probabilities. For every fixed nonnegative integer $`m`$ we have
```math
 \sup_{y\in\mathbb R^2}\sum_{|a|=L}|\partial^\nu P_a(y)|\le C_m
 \qquad (|\nu|\le m,\ L\ge0),
 \tag{7}
```
provided the parameters are restricted to a compact part of the above neighborhood with $`r<1`$. We keep this compact range of parameters throughout this section. Here $`\nu`$ is a two-dimensional multi-index. For a fixed word the transition at time $`i+1`$ depends on $`y`$ through an affine map of linear part $`B^i`$. A derivative of positive order $`j`$ of this factor is therefore bounded by $`C_j\|B^i\|^j`$. Apply the product rule and sum over words. At an undifferentiated position the sum of the two probabilities is one, and at a differentiated position the sum of the absolute derivatives is at most twice the bound just given. These estimates can be applied from the last position to the first, uniformly in the preceding letters. Summation over the differentiated positions costs a bounded factor for each derivative since $`\sum_{i\ge0}\|B^i\|`$ is uniformly bounded in this compact range. This proves (7).

The stationary law with these transitions will be denoted by $`\mu_0`$ on the letters. To realize it, start the state in $`h`$ on any finite interval and apply the transition rule. The state marginals remain $`h`$, giving consistent finite-dimensional laws on the whole time line. Almost surely all states are bounded by the square, so they equal the series (2).
Write $`e(x)=\exp(2\pi i x)`$. For every fixed integer $`m\ge1`$ and $`\ell\ge1`$,
```math
 \left|\int e(\ell G_0)\,d\mu_0\right|
 \le C_m\frac{\ell}{\alpha}(1+\ell)^{-m}.
 \tag{8}
```
Indeed, truncate (3) to $`L\ge1`$ future letters. For each fixed word the exponential is the product of $`e(\ell w y)`$ and a constant differing from one by at most $`2\pi\ell/\alpha`$. The constant part one gives zero after summing in the word by the uniformity of $`wZ`$. For the difference integrate by parts $`m`$ times in the direction of the row $`w`$, whose length is bounded below. The sum of the resulting absolute integrals of derivatives of $`h P_a`$ is bounded by (7) and the fixed compact support. Let $`L`$ tend to infinity to obtain (8).
