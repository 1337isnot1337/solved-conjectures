from pathlib import Path
def patch(path,pairs):
 file=Path('research/grekos-group-orders')/path
 text=file.read_text()
 for a,b in pairs:
  assert text.count(a)==(2 if path=="uniform.md" and a.startswith("2h-") else 1),(a,text.count(a))
  text=text.replace(a,b)
 file.write_text(text)
pairs=[(r'$`k=\lfloor\sqrt{h/2}\rfloor`$',r'$`k`$ the least integer at least two with $`h-k\le (k+1)2^{k-1}`$'),
 (r'2h-2k-\lceil h/k\rceil+2',r'2h-3k')]
patch('README.md',pairs+[
 ('The [proof of the uniform theorem]',r'In particular, the error from $`2h`$ is at most logarithmic, since $`k\le\lceil\log_2 h\rceil`$. The [proof of the uniform theorem]')])
patch('uniform.md',pairs+[
 ('put $`k`$ the least','let $`k`$ be the least'),
 (r'In particular $`S_T(h)/h\to2`$',r'Taking $`\lceil\log_2 h\rceil`$ in the defining inequality shows $`k\le\lceil\log_2 h\rceil`$. In particular $`S_T(h)=2h+O(\log h)`$'),
 (r'w=m-\lceil m/k\rceil',r'w=m-k-1'),
 (r'We have $`k\ge2`$, $`0\le w`$ and $`w+k\le m-1`$, since $`m\ge2k^2-k`$ gives $`\lceil m/k\rceil\ge2k-1\ge k+1`$.',r'We have $`h\ge3k`$. This is immediate at $`k=2`$, and for $`k\ge3`$ minimality gives $`h\ge k+k2^{k-2}`$. Thus $`m\ge4`$, $`w\ge0`$ and $`w+k=m-1`$.'),
 (r'\frac{m}{m-t}.',r'F(m-t),\qquad F(d)=1+\log_2\frac{m}{d}.'),
 (r'At $`t=w`$ the bound is at most $`k`$.',r'At $`t=w`$ the bound is $`F(k+1)\le k`$ by the defining inequality.'),
 (r'$`m/(m-t+u)`$',r'$`F(m-t+u)\le F(m-t)`$'),
 (r'Both are therefore at least $`d=m-t`$, giving',r'Both are therefore at least $`d=m-t`$. We have'),
 (r'''\frac{m}{d+u}+\frac{m}{d+v}\le\frac{m}{d}
```

by $`uv\ge d^2`$. This proves the incidence bound.''',r'''(d+u)(d+v)=(u-d)(v-d)+2d(u+v)\ \ge\ 2dm.
```

It follows that

```math
F(d+u)+F(d+v)=2+\log_2\frac{m^2}{(d+u)(d+v)}
\ \le\ 1+\log_2\frac{m}{d}=F(d).
```

This proves the incidence bound.''')])
patch('check_vector.py',[
 ('assert (m - t) ** 2 <= u * v','d = m - t\n                        assert 2 * d * m <= (d + u) * (d + v)'),
 ('h, m, w = 36, 32, 24','h, m, w, cut = 36, 32, 27, 24'),
 ('negative(total(*x[:w]))','negative(total(*x[:cut]))'),
 ('total(z, *x[:w])','total(z, *x[:cut])'),
 ('total(z, *x[w:], *x[w:])','total(z, *x[cut:], *x[cut:])'),
 ('Z = total(*x[:w])','Z = total(*x[:cut])'),
 ('[b2], x[:w], x[w:],','[b2], x[:cut], x[cut:],')])
patch('REVIEW.md',[
 (r'w=24`$',r'w=27`$'),
 ('protected length 56','protected length 59'),
 ('necessary for the two-vector count.',r'necessary for the two-vector count. For two vectors the lower bound on the product of the two new denominators follows by expanding $`(u-d)(v-d)\ge0`$ and using $`u+v\ge m`$. This gives a logarithmic bound even for highly unequal splits.')])
