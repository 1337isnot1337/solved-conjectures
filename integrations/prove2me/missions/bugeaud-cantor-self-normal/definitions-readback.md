For integers $`b,i\ge0`$ and real $`x`$, the digit is $`\max(0,\lfloor b\{b^ix\}\rfloor)`$, where $`\{y\}=y-\lfloor y\rfloor`$. Here $`b^0=1`$ even for $`b=0`$, and bases $`0`$ and $`1`$ always give digit zero.

For every real $`u`$, including negative values, the Cantor sample is $`\sum_{i=0}^\infty 2d_i(u)/3^{i+1}`$, where $`d_i(u)=\lfloor 2\{2^iu\}\rfloor`$ with $`\{y\}=y-\lfloor y\rfloor`$. Integer $`u`$ gives zero.

For arbitrary reals $`b,x`$, the step is $`T_b(x)=bx-\lfloor bx\rfloor`$, which is zero for integral $`bx`$.

A real $`b`$ is generic if $`b>1`$ and there exists a Borel probability measure $`\mu`$ on $`\mathbb R`$ with $`\mu([0,1])=1`$, absolutely continuous with respect to Lebesgue measure, such that $`T_b(y)=by-\lfloor by\rfloor`$ is measurable and preserves $`\mu`$, and for every continuous $`f:\mathbb R\to\mathbb R`$ one has $`\lim_{n\to\infty}n^{-1}\sum_{i=0}^{n-1}f(T_b^i(1))=\int_{\mathbb R}f\,d\mu`$. The zeroth iterate is the identity and the average at $`n=0`$ is defined as zero.
