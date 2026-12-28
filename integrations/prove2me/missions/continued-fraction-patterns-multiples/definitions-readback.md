For any real $`c,x`$, the stated approximation condition means $`c\le q|qx-a|`$ for every integer $`q\ge1`$ and every integer $`a`$. It holds automatically for $`c\le0`$. For positive $`c`$ no rational $`x`$ qualifies, and for $`c>1/2`$ no real $`x`$ qualifies since $`q=1`$ allows a nearest integer.

For every real $`x`$, the map $`G`$ takes $`x`$ to $`\{1/x\}`$, where $`\{u\}=u-\lfloor u\rfloor`$ even for negative $`u`$, and $`1/0=0`$, so $`G(0)=0`$.

For any real $`x`$ and nonnegative integer $`i`$, start with $`u_0=x-\lfloor x\rfloor`$ and put $`u_{j+1}=1/u_j-\lfloor1/u_j\rfloor`$ for every integer $`j\ge0`$. The partial quotient at position $`i`$ is the nonnegative integer $`\lfloor1/u_i\rfloor`$. The reciprocal of zero is zero, so upon reaching zero all subsequent quotients including that position are zero. For integral $`x`$ this starts at index zero.

For nonnegative integers $`k,i`$, real $`x`$ and a word $`(w_j)_{0\le j<k}`$ of nonnegative integers, occurrence at $`i`$ means $`\lfloor1/u_{i+j}\rfloor=w_j`$ for every integer $`0\le j<k`$, where $`u_0=x-\lfloor x\rfloor`$ and $`u_{h+1}=1/u_h-\lfloor1/u_h\rfloor`$ for $`h\ge0`$. With $`1/0=0`$, zero states give only zero entries thereafter. Zero letters and starting position zero are allowed, and an empty word occurs everywhere.

For every real $`x`$, define $`u_0=x-\lfloor x\rfloor`$, $`a_i=\lfloor1/u_i\rfloor`$ and $`u_{i+1}=1/u_i-a_i`$ for integers $`i\ge0`$, using $`1/0=0`$. The nonnegative integer sequence $`D_i(x)`$ is given by $`D_0=1`$, $`D_1=a_0`$ and $`D_{i+2}=a_{i+1}D_{i+1}+D_i`$ for every integer $`i\ge0`$. The recursion continues through zero states, so for integral $`x`$ the values alternate between one and zero beginning with one.
