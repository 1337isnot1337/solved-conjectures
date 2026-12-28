The disc is the set $`\{z\in\mathbb C:|z|<1\}`$, including zero and excluding the unit circle.

For every real $`t`$, the arc function has complex value $`e^{it}`$, where $`i`$ is the imaginary unit. The parameter is unrestricted, including zero and negative values.

For real $`q`$ and a sequence $`n:\mathbb N\to\mathbb N`$ indexed from zero, the gap condition means $`n_0\ge1`$ and $`q n_k\le n_{k+1}`$ in the reals for every $`k\ge0`$. The definition itself allows $`q\le1`$, so strict increase is not always required, and for $`q\le0`$ the inequalities after the initial condition are automatic.

For any function $`f:\mathbb C\to\mathbb C`$, complex sequence $`(a_k)_{k\ge0}`$ and sequence $`(n_k)_{k\ge0}`$ of nonnegative integers, the expansion condition means that for every complex $`z`$ with $`|z|<1`$, the finite sums $`\sum_{k\in F}a_k z^{n_k}`$ converge to $`f(z)`$ as finite subsets $`F\subseteq\mathbb N`$ increase by inclusion. The exponents may repeat or be zero, with $`0^0=1`$, and the condition imposes nothing on $`f`$ at or outside the unit circle.

For every $`f:\mathbb C\to\mathbb C`$ and every real $`r`$, including zero, negative values and values outside the unit interval, growth is the real number $`\frac1{2\pi}\int_0^{2\pi}\log(\max\{1,|f(re^{it})|\})\,dt`$ with natural logarithm and Lebesgue interval integral. No regularity is required and the integral defaults to zero if the integrand is not integrable.

For every $`f:\mathbb C\to\mathbb C`$, real $`r`$, complex $`w`$ and real $`\delta`$, proximity is $`\frac1{2\pi}\int_0^{2\pi}\log(\max\{1,(\max\{\delta,|f(re^{it})-w|\})^{-1}\})\,dt`$ with natural logarithm and Lebesgue interval integral. Neither $`r`$ nor $`\delta`$ is restricted to positive values. If $`\delta\le0`$ and $`f(re^{it})=w`$, the reciprocal of zero is defined as zero and the integrand is zero. For $`\delta\ge1`$ the integrand vanishes everywhere. The integral defaults to zero if the integrand is not integrable.
