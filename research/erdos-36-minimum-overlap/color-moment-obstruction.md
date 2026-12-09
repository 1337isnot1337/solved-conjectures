# A color-moment obstruction to finite attainment in Erdős 36

**Partial theorem, independent review pending.** If the two colors have equal sums of positions and equal sums of squared positions, their normalized maximum overlap is at least $`46343232/119685407>0.3872`$. More generally, if their position sums agree and this partition attains the limiting constant, its squared-position sums must differ by **more than $`n^3/32`$**. These statements apply to every pattern of tied shifts. They also exclude the first two matched moments in the centered case left by the [endpoint response test](endpoint-correlations.md#a-test-after-the-cell-means-have-moved). [Exact rational checks](check_color_moment_obstruction.py)

## Two test polynomials for the difference distribution

Scale the board to $`[-1,1]`$. Let $`f`$ be the red density, $`0\le f\le1`$, of integral one, and give blue density $`1-f`$ on the board. Take independent red and blue positions $`X,B`$ with these densities. The density of $`Y=X-B`$ is the signed overlap up to the choice of shift sign. Write $`D`$ for its supremum. For a binary partition on $`2n`$ equal cells this is exactly $`m/n`$, by affine interpolation between the native knots. Haugland gives an unrestricted limiting upper bound below $`0.381`$. Thus a lower bound exceeding this number on any specified family excludes attainment there. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704) · [Haugland's construction](https://arxiv.org/abs/1609.08000)

Use the red moments
```math
 a=\mathbb E X,\quad t=\mathbb E X^2-1/3,\quad b=\mathbb E X^3,\quad
 v=\mathbb E X^4-1/5,\quad c=\mathbb E X^5.
```
Reflect the board if necessary to make $`b\ge0`$. Since the two densities sum to one, the odd moments of $`-B`$ agree with those of $`X`$ and its second and fourth moments are $`1/3-t`$ and $`1/5-v`$. Integration over the positive half gives $`b\le1/4`$, $`\lvert c\rvert\le1/6`$, and the box gives $`\lvert v\rvert\le1/5`$. Independence and the binomial formula yield
```math
\begin{aligned}
\mathbb E Y&=2a,&\quad \mathbb E Y^2&=2/3+2a^2,
\\ \mathbb E Y^3&=2b+2a,& \mathbb E Y^4&=16/15+8ab-6t^2,
\\ &&\mathbb E Y^6&=16/7+12ac-30tv+20b^2 .
\end{aligned}
```
In particular the sixth red and blue moments enter only through their known sum $`2/7`$.

For any real polynomial $`T`$ one has $`\mathbb E T(Y)\le D\int_{-2}^2 \max(T(x),0)\,dx`$. Use
```math
\begin{aligned}
P(x)&=(25/16-x^2)(25/9-x^2)^2,
\\ Q(x)&=-(x+4/3)(x-1)(x-5/3)(x-7/4).
\end{aligned}
```
The positive integrals $`I_P,I_Q`$ are $`112296875/6967296`$ and $`119685407/14929920`$. Integrate $`P`$ on $`[-5/4,5/4]`$ and $`Q`$ on $`[-4/3,1]`$ and $`[5/3,7/4]`$. Put $`b_0=3/32`$. Substitution of $`a=t=0,b=b_0`$ in the two moment functionals gives the reference ratios
```math
 p_*=\frac{43589872}{112296875},\qquad q_*=\frac{46343232}{119685407}.
```
The two coefficients of $`x^2,x^4`$ in $`P`$ are $`p_2=-10625/648`$ and $`p_4=1025/144`$, and its leading coefficient is minus one. For $`0\le b\le b_0`$ the comparison with the reference point gives
```math
 D\ge p_*-\frac{6p_4t^2+6\lvert t\rvert+
     2\lvert p_2\rvert a^2+8p_4 b_0\lvert a\rvert+2\lvert a\rvert}{I_P}.
```
Indeed the change of its sixth-degree term is $`20(b_0^2-b^2)+30tv-12ac`$. For $`b\ge b_0`$ the change in the expectation of $`Q`$ is
```math
 \frac{37}{6}(b-b_0)+6t^2-\frac{44}{9}a-\frac89a^2-8ab.
```
Consequently
```math
 D\ge q_*-\frac{(44/9+2)\lvert a\rvert+8a^2/9}{I_Q}.
```

At $`a=t=0`$ the smaller of the two bounds is $`q_*`$, proving the first assertion. At $`a=0`$ and $`\lvert t\rvert\le1/64`$ the smaller bound is $`342912329/898375000>0.3817`$. There is also an open neighborhood of the matched moments with a uniform strict gap. For $`\lvert a\rvert\le1/160`$ and $`\lvert t\rvert\le1/128`$ the two bounds are at least $`6866661133/17967500000`$ and $`228499488/598427035`$ respectively. Both exceed $`0.3818`$. The unrestricted constant can be smaller because its infimum ranges over all balanced densities.

## The finite obstruction

Index positions from zero to $`2n-1`$. The midpoint of cell $`i`$ on the scaled board is $`(i-(2n-1)/2)/n`$. Equal position sums are equivalent to $`a=0`$. In this case integrating the square across each cell and using the balance gives
```math
 2t=\frac{\sum_{\mathrm{red}}i^2-\sum_{\mathrm{blue}}i^2}{n^3}.
```
The common within-cell variance cancels. If the squared-position difference is at most $`n^3/32`$ in absolute value, the preceding $`0.3817`$ bound beats Haugland's construction. This proves the necessary separation. Changing the index origin leaves the squared-position difference unchanged when the position sums match. Centered partitions in which each red cell mirrors a blue cell have $`t=0`$ by reflection and are excluded as well.

For example, `110000101100111110100000101011011100` has both position sums equal and $`t=-1/729`$. All 36 cells are endpoints of maximizing pairs. Its positive maximizing shifts are 1 through 4, and the negative magnitudes are 4 through 7, 9 and 11. Its own normalized peak is $`1/2`$, so the earlier uniform exchange also excludes it. Dilation preserves the normalized profile and these moments while extending the tied runs. The bound applies independently of endpoint coverage and of the existence of a weak native direction.

**Attribution and scope.** The difference-distribution formulation, moment identities obtained by binomial expansion, and domination by the integral of a positive part are standard. The earlier window-moment result controls reconstruction from local cell data. Here the red color's global moments restrict which profiles can attain the limit. The two factored rational test polynomials were selected after a numerical moment optimization. Only their displayed coefficients and exact integrals enter the proof. A bounded comparison included White's Fourier and moment bounds, Haugland's construction, the maintained bounds catalogue, both repository branches and the existing #36 reviews. Independent review of this conditional lower bound is pending. It excludes profiles by comparison with a known competitor. An ordinary distance exchange from every excluded word and the exact unrestricted constant remain open. [White](https://arxiv.org/pdf/2201.05704) · [Earlier window-moment theorem](window-moments.md) · [Bounds catalogue](https://teorth.github.io/optimizationproblems/constants/1b.html) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278)
