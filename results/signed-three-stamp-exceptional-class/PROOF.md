# The signed three-stamp range for h = 60k − 1

The theorem and proof are NHLOCAL’s, developed with OpenAI ChatGPT (GPT-6.2). This is the repository’s exposition. [`check_signed_stamps.py`](check_signed_stamps.py) checks the interval criterion against direct sumsets for small $h$, recomputes the classification for many $k$, and confirms the extremal sets directly.

## Statement

For a finite set $A$ of integers and $h\ge 1$, let $hA$ be the set of sums of exactly $h$ elements of $A$, with repetition. Let $\ell_h(A)$ be the largest $R$ with $`\{0,1,\dots,R\}\subseteq hA`$. Let $M(h)$ be the maximum of $\ell_h(A)$ over three-element sets $A$ with $\min A<0$. In the notation of van Doorn, Monticone and Nathanson this is the extremal function for signed bases with $k=2$. Write $N=(h^2+6h+1)/4$, which is an integer when $h\equiv 3\pmod 4$.

**Theorem.** Let $k\ge 1$ and $h=60k-1$.

- If $7\nmid k$, then $M(h)=N-4$, and the only extremal set is $`\{-3,\,4,\,30k-3\}`$.
- If $7\mid k$, then $M(h)=N-6$. The extremal sets are $`\{-10k,\,10k+2,\,20k-1\}`$, together with $`\{-5,\,6,\,30k-5\}`$ exactly when $11\nmid k$.

## An interval criterion

Write a three-element set with a negative element uniquely as $`\{-q,\,x-q,\,y-q\}`$ with $q>0$ and $0<x<y$. A sum of $h$ elements that uses $x-q$ exactly $s$ times and $y-q$ exactly $t$ times equals $sx+ty-hq$. So $n\in hA$ exactly when

```math
z=n+hq=sx+ty\quad\text{for some integers } s,t\ge 0 \text{ with } s+t\le h.
```

Put $P=(x-1)(y-1)$ and $U=hy-(y-x-1)(y-1)$.

**Lemma.** (i) If $\gcd(x,y)=1$ and $P\le hq$, then every $n$ with $0\le n\le U-hq$ lies in $hA$. (ii) If $\ell_h(A)=R\ge h+1$, then $\gcd(x,y)=1$, $y\le h+1$, $P\le hq$ and $R+hq\le U$.

*Proof of (i).* Let $P\le z\le U$. Choose $s\in[0,y-1]$ with $sx\equiv z\pmod y$ and set $t=(z-sx)/y$. If $t\le -1$, then $z\le (y-1)x-y=P-1$, which is impossible. If $s+t\ge h+1$, then $z=(s+t)y-s(y-x)\ge (h+1)y-(y-1)(y-x)=U+1$, which is also impossible. So $t\ge 0$ and $s+t\le h$.

*Proof of (ii).* The representations of $0$ and $1$ give two pairs $(s,t)$ whose values of $sx+ty$ differ by $1$, so $\gcd(x,y)=1$. Suppose $y>h+1$. Then the $h+2$ amounts $0,\dots,h+1$ have representations whose coefficients $s$ lie in $[0,h]$. Two of them share the same $s$, so their difference is a positive multiple of $y$ at most $h+1$, a contradiction. Hence $y\le h+1\le R+1$.

Among any $y$ consecutive values of $z$, one satisfies $z\equiv -x\pmod y$, and any representation of it has $s\equiv -1\pmod y$, so $s\ge y-1$. Apply this to the amounts $0,\dots,y-1$. Some $z\le y-1+hq$ is at least $(y-1)x$, so $hq\ge (y-1)(x-1)=P$. Apply it to the amounts $R-y+1,\dots,R$. Some $z\ge R-y+1+hq$ satisfies $z\le hy-s(y-x)\le hy-(y-1)(y-x)$, so $R+hq\le U$. ∎

So when $\ell_h(A)\ge h+1$, it equals $U-hq$ exactly.

## The classification

Expanding gives $U-P=hy-(y-1)(y-2)$. For $h=60k-1$ put $d=y-(30k+1)$; then

```math
U-P=N-d^2,\qquad \ell_h(A)=N-d^2-\delta\quad\text{with}\quad \delta=hq-P\ge 0,
```

whenever $\ell_h(A)\ge h+1$. The set $`\{-10k,10k+2,20k-1\}`$ has range $N-6$, as shown below, and $N-6\ge h+1$. So it suffices to find all coprime $(q,x,y)$ with $q>0$, $0<x<y$ and $d^2+\delta\le 6$. Then $\lvert d\rvert\le 2$ and $\delta\le 6-d^2$. Put $`b=x-1\in[0,\,30k+d-1]`$ and $c=2q-b$. Substituting $h=60k-1$ and $y-1=30k+d$ into $\delta=hq-b(y-1)$ gives

```math
(60k-1)\,c=2\delta+(2d+1)\,b .
```

The right side is small compared with $60k-1$, which leaves few values of $c$. In each case $c=0$ together with $b=\delta=0$ would force $q=0$, which is excluded.

- **$`d=0`$.** The right side lies in $`[0,\,30k+11]`$, so $c=0$ and $b=\delta=0$. Excluded.
- **$`d=1`$.** The right side lies in $`[0,\,90k+10]`$, so $`c\in\{0,1\}`$. For $c=1$, $3b=60k-1-2\delta$ and $q=(b+1)/2$, so $b$ is odd. Then $x=b+1$ and $y=30k+2$ are both even. Excluded.
- **$`d=-1`$.** The right side $2\delta-b$ lies in $`[-(30k-2),\,10]`$, so $c=0$. Then $b=2\delta$, $q=\delta\ge 1$, $`x=2\delta+1\in\{3,5,7,9,11\}`$ and $y=30k$. Coprimality excludes $3$, $5$ and $9$. It allows $x=7$ (with $\delta=3$) exactly when $7\nmid k$, and $x=11$ (with $\delta=5$) exactly when $11\nmid k$. The deficits $d^2+\delta$ are $4$ and $6$.
- **$`d=-2`$.** Here $\delta\le 2$ and the right side $2\delta-3b$ lies in $`[-(90k-9),\,4]`$, so $`c\in\{-1,0\}`$. If $c=0$, then $b=2q\ge 2$ and $3b=2\delta\le 4$, a contradiction. If $c=-1$, then $3b=60k-1+2\delta$ forces $\delta\equiv 2\pmod 3$, so $\delta=2$. Then $b=20k+1$, $x=20k+2$, $q=10k$ and $y=30k-1$. These are coprime because $3x-2y=8$ and $y$ is odd. The deficit is $6$.
- **$`d=2`$.** Here $\delta\le 2$, the right side lies in $`[0,\,150k+9]`$, and $`c\in\{0,1,2\}`$. Reducing modulo $5$ gives $c+2\delta\equiv 0$, so $c=1$ and $\delta=2$. Then $x=12k$ and $y=30k+3$ are both divisible by $3$. Excluded.

By part (i) of the lemma, each surviving triple attains $N-d^2-\delta$. The three survivors, in the form $`\{-q,x-q,y-q\}`$, are:

- $`\{-3,\,4,\,30k-3\}`$ with deficit $4$, when $7\nmid k$;
- $`\{-5,\,6,\,30k-5\}`$ with deficit $6$, when $11\nmid k$;
- $`\{-10k,\,10k+2,\,20k-1\}`$ with deficit $6$, always.

No triple has deficit $5$ or less other than the first. Taking the least available deficit proves the theorem. ∎

## Checks and examples

- At $h=59$ the optimum is $955=N-4$, from $`\{-3,4,27\}`$ only.
- At $h=419$ ($k=7$) the optimum is $44513=N-6$, attained by $`\{-70,72,139\}`$ and $`\{-5,6,205\}`$.
- At $h=4619$ ($k=77$) only $`\{-770,772,1539\}`$ attains $N-6$.

The checker also tests the lemma against direct sumsets for all small triples with $2\le h\le 8$.
