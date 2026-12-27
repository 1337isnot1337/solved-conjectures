# A five-fourths bound for Rosen’s greedy pair count

OpenAI Codex and Cinna Davis, 27 December 2026

Let $`a_0=0`$ and $`a_1=1`$. After $`a_k`$, take the smallest integer $`n`$ for which fewer than $`n`$ pairs $`0\le i\le j\le k`$, $`j\ge1`$ have $`a_i+a_j\le n`$. This is the convention with zero in [Erdős 1977, p. 71](https://www.renyi.hu/~p_erdos/1977-27.pdf#page=29) and the [corrected problem 954](https://www.erdosproblems.com/954). Count pairs in the resulting infinite sequence by

```math
 R(n)=\#\{(i,j):0\le i\le j,\ j\ge1,\ a_i+a_j\le n\}.
```

**Theorem.** For every integer $`n\ge0`$,

```math
 n\le R(n)\le \frac54 n .
 \tag{1}
```

This is a partial result for [issue 1152](https://github.com/1337isnot1337/solved-conjectures/issues/1152). It improves the upper factor $`\sqrt2`$ proved by [Javi Lopez](https://github.com/Javilop/erdos-954-rosen/blob/08699bcd09e90d282cb800d372a9ef97fa2f5736/paper.tex), following [Dominik-O22’s eventual bound](https://github.com/Dominik-O22/erdos954-lean). Whether $`R(n)/n\to1`$ and whether $`R(n)-n=O_\varepsilon(n^{1/4+\varepsilon})`$ for every $`\varepsilon>0`$ remain open here.

Lopez bounds the range of partners of a term by using superadditivity. We use the contact identities to get a smaller bound in intervals separated from zero. The proof needs a weighted estimate for all earlier terms, obtained by integrating the pair-count lower bound. Two checks on a finite prefix, described in §5, use only integer arithmetic.

## 1. Contacts and elementary bounds

For real $`t\ge0`$ put $`A(t)=\#\{i\ge1:a_i\le t\}`$. Call $`y=a_k`$ a contact. The terms increase strictly,

```math
 R(n)\ge n,\qquad R(a_k)=a_k.
 \tag{2}
```

Indeed until the next term the count is at least the argument, and at the first failure it is one short by monotonicity. Inserting the new term adds just its pair with zero at that argument and no pairs at smaller arguments. This proves the assertions by induction, starting with zero and one. The finite count using any fixed prefix eventually fails.

For clarity we recall the triangular increment and superadditivity used by Lopez, who credits DavidS416 and jgabel27. With $`T_j=j(j+1)/2`$,

```math
 a_j\le T_j,\qquad a_k-a_{k-h}\ge T_h\quad (0\le h\le (k+1)/2).
```

The first bound follows since the preceding prefix has just $`T_j-1`$ eligible pairs when $`j\ge1`$. Prove the second by induction on $`h`$ for fixed $`k`$. For $`0\le t\lt h`$, all $`t+1`$ pairs of $`k-t`$ with indices $`0,\ldots,t`$ have sums in $`(a_{k-h},a_k]`$ by the earlier increments and $`a_t\le T_t`$. They are distinct unordered pairs. Use (2) at both endpoints. For $`i\le j`$ take $`k=i+j`$ and $`h=i`$ to get $`a_{i+j}\ge a_i+a_j`$.

Thus all the eligible pairs with index sum at most $`k`$ count at $`a_k`$. There are $`\lfloor(k+2)^2/4\rfloor-1\ge k^2/4`$ such pairs. Together with $`t\lt T_{A(t)+1}`$ this gives

```math
 \sqrt{2t}-\tfrac32\le A(t)\le 2\sqrt t .
 \tag{3}
```

## 2. A weighted lower bound

Write

```math
 L=\frac{13}{10},\qquad
 J(s)=\sum_{1\le i,\ a_i\le s}(\sqrt s-\sqrt{a_i})
     =\frac12\int_0^s\frac{A(t)}{\sqrt t}\,dt .
```

We claim that, for all real $`s\ge0`$,

```math
 J(s)\ge s/L-\sqrt s .
 \tag{4}
```

Let $`U(t)=\max\{\sqrt2,A(t)/\sqrt t\}`$ for $`t>0`$. Then $`\sqrt2\le U\le2`$. Integrating the ordered positive pair count gives

```math
 \begin{aligned}
 \int_0^s U(t)U(s-t)\sqrt{t(s-t)}\,dt
 &\ge\int_0^s A(t)A(s-t)\,dt
 \\ &=\int_0^s \big(2R(\lfloor u\rfloor)-2A(u)-A(u/2)\big)\,du
 \\ &\ge s^2-2s-\frac{2(4+\sqrt2)}{3}s^{3/2}.
 \end{aligned}
```

The equality counts each ordered positive pair with weight $`\max(0,s-a_i-a_j)`$. For $`\sqrt2\le v,w\le2`$ one has

```math
 vw\le2+\frac{2+\sqrt2}{2}(v+w-2\sqrt2)
```

by checking the four corners. Use $`\int_0^s\sqrt{t(s-t)}\,dt=\pi s^2/8`$ and $`\sqrt{t(s-t)}\le s/2`$. The first integral above is at most

```math
 \frac{\pi}{4}s^2+(2+\sqrt2)s
 \left(\frac12\int_0^s U(t)\,dt-\frac{s}{\sqrt2}\right).
```

By (3), $`\frac12\int_0^s U(t)\,dt\le J(s)+\frac32\sqrt s`$. It follows for $`s\ge4`$ that

```math
 J(s)\ge
 \left(\frac1{\sqrt2}+\frac{1-\pi/4}{2+\sqrt2}\right)s-3\sqrt s .
```

Indeed $`3/2+2(4+\sqrt2)/(3(2+\sqrt2))+1/(2+\sqrt2)\lt3`$. The coefficient of $`s`$ exceeds $`10/13+1/2000`$ by $`\pi\lt22/7`$, $`\sqrt2\lt99/70`$ and $`1/\sqrt2>707/1000`$. This proves (4) for $`s\ge H=16\,000\,000`$. The finite check in §5 covers the remaining interval.

## 3. Windows away from zero

For integers $`x\ge h\ge0`$,

```math
 A(x+h)-A(x)\le L\sqrt h .
 \tag{5}
```

Fix a positive contact $`y`$ and put $`N(t)=A(y)-A(y-t)`$ for integers $`0\le t\le y/2`$. Choose $`h`$ maximizing $`N(t)-L\sqrt t`$. Each of the $`N(h)`$ terms in $`(y-h,y]`$ contributes a zero pair there. For each positive $`a_i\le h`$, precisely $`N(h)-N(a_i)`$ of those terms can be paired with $`a_i`$ while still having sum at most $`y`$. There is no repetition since the larger terms are strictly above $`h`$. Thus

```math
 h\ge R(y)-R(y-h)\ge
 N(h)+\sum_{1\le i,\ a_i\le h}\big(N(h)-N(a_i)\big)
 \ge N(h)+LJ(h).
```

By (4) this forces $`N(h)\le L\sqrt h`$, hence $`N(t)\le L\sqrt t`$ throughout the range. For an arbitrary nonempty window in (5) take its last term as $`y`$ and use $`t=y-x\le h\le x`$.

We also get the improved global estimate

```math
 A(t)\le B\sqrt t,\qquad B=193/100 .
 \tag{6}
```

Take $`y=a_k`$ with $`k\ge2`$ and let $`m=\lfloor k/2\rfloor`$. By superadditivity $`a_m\le y/2`$. Each positive index $`i\le m`$ has at least $`k-L\sqrt{a_i}`$ positive partners by (5). Count the corresponding rows and columns in the ordered representation count, subtracting the $`m^2`$ overlap. Include the pairs with zero and the diagonal correction. Then

```math
 \begin{aligned}
 2y&\ge 2k+m+2mk-m^2-2L\sum_{i=1}^m\sqrt{a_i}
 \\ &\ge 2k+m+2mk-m^2-\tfrac12 L^2(m+1)^2
 \\ &\ge (3/4-L^2/8)k^2 .
 \end{aligned}
```

The middle inequality uses (4) in $`m\sqrt{a_m}-J(a_m)\le(m+1)\sqrt{a_m}-a_m/L\le L(m+1)^2/4`$. For the last one use $`(k-1)/2\le m\le k/2`$. Since $`2/(3/4-L^2/8)=1600/431\lt B^2`$, this proves (6) at contacts, and hence everywhere. The first term satisfies it directly.

## 4. Counting new sums

Fix $`n>H`$, let $`y=a_k\le n\lt a_{k+1}`$ and put $`s=n-y`$. There is nothing to prove when $`s=0`$. If $`s>y/2`$, then by (6)

```math
 R(n)\le k(k+3)/2\le (B^2/3)n+3\sqrt n\le 5n/4.
```

Suppose $`1\le s\le y/2`$. For a positive term $`t\le y`$ let $`w(t)`$ count its positive partners with sum in $`(y,y+s]`$. For $`t\le s`$ all these partners lie in $`(y-t,y]`$, so $`w(t)\le L\sqrt t`$. For $`s\lt t\le y-s`$ they lie in $`(y-t,y-t+s]`$, so $`w(t)\le L\sqrt s`$. For $`y-s\lt t\le y`$ put $`u=y-t`$. By (3) and (6),

```math
 \begin{aligned}
 w(t)&=A(u+s)-A(u)\le B\sqrt{s+u}-\sqrt{2u}+3/2
 \\ &=L\sqrt s+3/2+\sqrt s\,f(\sqrt{u/s}),
 \\ f(v)&=B\sqrt{1+v^2}-\sqrt2\,v-L .
 \end{aligned}
```

On $`[0,1]`$ the function $`f`$ is decreasing and positive since $`B\lt2`$ and $`f(1)>0`$. For $`0\le v\le1`$ the number of these last terms with $`u\le sv^2`$ is at most $`L(\sqrt s\,v+1)`$ by (5) with width $`\min(s,\lfloor sv^2\rfloor+1)`$. Integrating the counting bound against $`-f'`$ and including the endpoint term at one gives

```math
 \sum_{y-s\lt t\le y} f(\sqrt{(y-t)/s})
 \le L\sqrt s\int_0^1 f(v)\,dv+Lf(0).
```

The sums over $`t`$ here and below run through positive terms only. We have $`L\int_0^1 f\lt3/10`$. Indeed $`\sqrt{1+v^2}\le1+v^2/2-v^4/12`$ on this interval by squaring. Its majorant integrates to $`23/20`$ and $`1/\sqrt2>7/10`$.

At most $`L\sqrt s`$ terms are in the last range. The new diagonal pairs also number at most $`L\sqrt s`$ by (5) on $`(\lfloor y/2\rfloor,\lfloor(y+s)/2\rfloor]`$. No new pair uses zero. Adding the three row bounds with that diagonal correction gives

```math
 \begin{aligned}
 2(R(n)-y)
 &\le kL\sqrt s-LJ(s)+\tfrac52 L\sqrt s
       +Ls\int_0^1 f(v)\,dv+Lf(0)\sqrt s
 \\ &\le 2.51\sqrt{ys}-0.7s+6\sqrt s .
 \end{aligned}
```

Here $`BL=2.509`$ and $`L(7/2+f(0))\lt6`$. Finally

```math
 y+1.255\sqrt{ys}-0.35s \le 1.247(y+s)
```

because $`1.255^2\lt4(0.247)(1.597)`$. Hence $`R(n)\le1.247n+3\sqrt n\le5n/4`$. The proof gives $`\limsup R(n)/n\le1.247`$ as well.

## 5. Finite prefix

The verifier uses the definition with no supplied terms. At each integer $`n`$ the running count after adding the scheduled positive pairs of sum $`n`$ is exactly the count for the preceding prefix. A deficit inserts $`n`$, adds its pair with zero and schedules the new positive pairs once, stopping at $`H`$. The code checks $`4R(n)\le5n`$ at each integer through $`H`$.

To check (4), view $`J(z^2)+z-z^2/L`$ as a function of $`z\ge0`$. Between consecutive square roots of terms it is a concave quadratic. It suffices to check zero, the square roots of the selected terms and $`\sqrt H`$. At an endpoint $`s`$ let $`m`$ terms precede it. For $`D=10^6`$ the integer

```math
 (m+1)\lfloor D\sqrt s\rfloor -
 \sum_{i=1}^m(\lfloor D\sqrt{a_i}\rfloor+1)
```

is a lower bound for $`D(J(s)+\sqrt s)`$. The verifier compares this integer times 13 with $`10Ds`$. At $`H`$ it may include a term equal to $`H`$ in both parts, which preserves the lower bound. The pair counters fit in unsigned 16 bits since at most $`2\sqrt H`$ positive terms are used by (3). All other arithmetic uses Python integers.
