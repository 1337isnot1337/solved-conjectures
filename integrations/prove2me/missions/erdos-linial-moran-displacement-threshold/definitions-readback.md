# Displacement and the two radii

Let $`n`$ be any nonnegative integer. Write $`I_n=\{i\in\mathbb N:0\le i<n\}`$, with $`0\in\mathbb N`$, and let $`S_n`$ be the set of all bijections from $`I_n`$ to itself.

For every $`\pi\in S_n`$ and every function $`f:I_n\to I_n`$, define the displacement by
```math
D(\pi,f)=\max_{i\in I_n}\bigl|\pi(f(i))-i\bigr|.
```
The function $`f`$ need not be bijective. The absolute difference uses the ordinary integer representatives of the two indices, with no wraparound.

For $`n>0`$ and $`s\in I_n`$, define two functions on $`I_n`$ by
```math
R_s(i)=(s+i)\bmod n,\qquad
F_s(i)=\bigl(s+(n-1-i)\bigr)\bmod n.
```
Each remainder lies in $`I_n`$. Thus $`F_s`$ reverses the index before adding the shift.

The cyclic radius and the dihedral radius, respectively, are the natural numbers
```math
\begin{aligned}
C(n)&=\max_{\pi\in S_n}\ \min_{s\in I_n}D(\pi,R_s),
\\ H(n)&=\max_{\pi\in S_n}\ \min_{s\in I_n}
       \min\{D(\pi,R_s),D(\pi,F_s)\}.
\end{aligned}
```

When $`n=0`$, the index set is empty and there is one permutation and one function, both empty. The empty finite supremum in the displacement and the natural-number infimum over the empty set of shifts are both taken to be $`0`$. Hence $`D(\pi,f)=0`$ in this case and $`C(0)=H(0)=0`$.
