# Square classes at offsets four apart

**Partial theorem.** If $`a<b`$ are positive integers with $`\mathrm{rad}(a)=\mathrm{rad}(b)`$ and $`\mathrm{rad}(a+4)=\mathrm{rad}(b+4)`$, then $`b/a`$ and $`(b+4)/(a+4)`$ are different modulo rational squares. The proof uses both aligned support equalities. For example $`2\cdot6`$ and $`12\cdot16`$ have the same radical and square class as whole products. The corresponding two-term statement for gap three already fails at $`(a,b)=(5,125)`$, since the ratios are 25 and 16. None of these examples matches a full Erdős–Woods triple.

## A norm-four calculation

For integers $`2<X<Y`$, suppose $`X^2-4`$ and $`Y^2-4`$ have identical prime support and the same squarefree part. Then $`X`$ is a power of two and $`Y=X^2-2`$. Conversely all $`X=2^b`$ with $`b\ge2`$ give such a pair.

Let $`s`$ and $`R`$ be the common squarefree part and radical. We have $`s>1`$ since $`z^2-4`$ lies strictly between $`(z-1)^2`$ and $`z^2`$ for $`z\ge3`$. As in the [norm-one argument](pell-squareclasses.md), put $`D=R^2/s`$. There are positive integer solutions $`X^2-Du^2=Y^2-Dw^2=4`$ with all primes of $`w`$ dividing $`D`$.

The numbers $`(z+v\sqrt D)/2>1`$ from positive solutions of $`z^2-Dv^2=4`$ are the powers of the smallest such number, $`\alpha=(t+v_1\sqrt D)/2`$. To see the group statement, allow both signs of the square-root coefficient and include 1. For $`D\equiv1\pmod4`$ these are the positive norm-one units of $`\mathbb Z[(1+\sqrt D)/2]`$. For $`4\mid D`$ use $`\mathbb Z[\sqrt{D/4}]`$. For $`D\equiv2,3\pmod4`$ the equation forces both coordinates even, giving $`\mathbb Z[\sqrt D]`$. In each case there are only finitely many units between 1 and a fixed bound because the trace is an integer and determines the unit above 1. Division by powers of the smallest unit gives the assertion.

Thus $`(Y+w\sqrt D)/2=\alpha^j`$ for $`j\ge2`$, since the solution with trace $`X`$ is smaller. Put $`V_0=0,V_1=1,V_{i+1}=tV_i-V_{i-1}`$. Then $`t\ge3`$, $`w=v_1V_j`$, and $`V_l\mid V_j`$ for every $`l\mid j`$ by the power formula. We show that the assumption that every prime of $`V_j`$ divides $`D`$ forces $`j=2`$ and $`t`$ a power of two.

Suppose an odd prime $`l=2h+1`$ divides $`j`$. If $`t`$ is odd then $`D`$ is odd, since $`t^2-Dv_1^2=4`$. Thus an even $`V_l`$ is immediately impossible. For even $`t`$, $`V_l`$ is odd by its recurrence. It remains to handle odd $`V_l`$. Factor

```math
V_l=(V_{h+1}-V_h)(V_{h+1}+V_h).
```

Both factors exceed one since $`t\ge3`$. They are odd and coprime, using the coprimality of successive terms. For any odd $`p\mid D`$, the recurrence has a double root modulo $`p`$, giving $`V_l\equiv l(t/2)^{l-1}\pmod p`$. Here $`t/2`$ denotes division in the residue field and is nonzero because $`t^2\equiv4\pmod p`$. Hence only $`p=l`$ could divide both $`D`$ and $`V_l`$. The two coprime factors require at least two primes, a contradiction.

This leaves $`j`$ a power of two. Since $`V_2=t`$ and $`\gcd(t,D)\mid4`$, the support condition forces $`t`$ to be a power of two at least four. If $`4\mid j`$, then $`V_4=t(t^2-2)`$ divides $`V_j`$. The integer $`t^2-2`$ has 2-adic valuation one and has an odd prime factor. That prime cannot divide $`D`$, since $`D\mid t^2-4`$. Thus $`j=2`$, and the only smaller trace is $`X=t`$, giving $`Y=t^2-2`$. Conversely $`Y^2-4=t^2(t^2-4)`$, and $`t^2-4`$ is even, so every such power of two has the stated whole-product properties. For the classical use of norm four at spacing four see [Lehmer, Theorem 3](https://doi.org/10.1215/ijm/1256067456).

## Returning to the aligned terms

Coincidence of the two ratio classes would make $`a(a+4)`$ and $`b(b+4)`$ equal in rational square class, and the matching hypotheses give equal radicals of those products. Apply the calculation to $`X=a+2`$, $`Y=b+2`$. It forces $`b+4=Y+2=X^2`$ to be a power of two, whereas $`a+4=X+2=2(2^{b_0-1}+1)`$ for $`X=2^{b_0}`$ with $`b_0\ge2`$. Its odd factor exceeds one, contrary to aligned equality at the second offset.

Together with the gap-one and gap-two proof this excludes a repeated ratio class at spacings 1, 2 and 4 throughout a matching block. The full conjecture still allows the classes at all these spacings to differ.
